-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SuppFinTw.cover_gam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:39:12.199949+00:00
-- url     : https://prove2.me/submissions/05142a6b-5747-458c-b257-238c8c4d6864

import Mathlib
import Definitions.hex_ed.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfTwistConjugatePlace
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_bf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSupportOfTwist
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d5.hex_14.Thm_GlobalTheory_OpTrace_finite_range
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppFinTw
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.SuppFinTw
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] (θ : G →* G) (K Γ : Subgroup G) (δ : G)
    (hG : Good θ K δ)
    (hfin : Finite (DoubleCoset.Quotient ((Γ.subgroupOf (twCent θ δ) : Subgroup (twCent θ δ)) : Set (twCent θ δ))
      ((cptPart (twCent θ δ)).subgroupOf (twCent θ δ) : Set (twCent θ δ))))
    (F : Set G) (hF : F.Finite) :
    ∃ F' : Set G, F'.Finite ∧ ∀ t ∈ twCent θ δ, ∀ f ∈ F, ∃ γ ∈ Γ, ∃ f' ∈ F', ∃ k ∈ K, t * f = γ * f' * k := by
  set T := twCent θ δ with hT
  set Tc := cptPart T with hTc
  let L : G → Subgroup G := fun f => T ⊓ K.map (MulAut.conj f).toMonoidHom
  have hL : ∀ f, Finite (Tc ⧸ (L f).subgroupOf Tc) := fun f => by
    have h : ((L f).subgroupOf Tc).index ≠ 0 := (hG.2 f).2
    haveI : ((L f).subgroupOf Tc).FiniteIndex := ⟨h⟩
    exact Subgroup.finite_quotient_of_finiteIndex
  let Rr : Set G := Set.range fun q : DoubleCoset.Quotient ((Γ.subgroupOf T : Subgroup T) : Set T)
    ((Tc.subgroupOf T : Subgroup T) : Set T) => ((Quotient.out q : T) : G)
  let P : G → Set G := fun f => Set.range fun q : Tc ⧸ (L f).subgroupOf Tc => ((q.out : Tc) : G)
  have hRr : Rr.Finite := Set.finite_range _
  have hP : ∀ f, (P f).Finite := fun f => by
    haveI := hL f
    exact Set.finite_range _
  refine ⟨⋃ f ∈ F, (fun p : G × G => p.1 * p.2 * f) '' (Rr ×ˢ P f),
    hF.biUnion fun f _ => (hRr.prod (hP f)).image _, fun t ht f hf => ?_⟩
  obtain ⟨h, c, hh, hc, e⟩ := DoubleCoset.mk_out_eq_mul (Γ.subgroupOf T) (Tc.subgroupOf T) (⟨t, ht⟩ : T)
  set r : T := Quotient.out (DoubleCoset.mk (Γ.subgroupOf T) (Tc.subgroupOf T) (⟨t, ht⟩ : T)) with hr
  have hhΓ : (h : G) ∈ Γ := Subgroup.mem_subgroupOf.1 hh
  have hcT : (c : G) ∈ Tc := Subgroup.mem_subgroupOf.1 hc
  have e' : (r : G) = h * t * c := by rw [e]; rfl
  obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul ((L f).subgroupOf Tc) (⟨(c : G)⁻¹, inv_mem hcT⟩ : Tc)
  set σ : Tc := (QuotientGroup.mk (⟨(c : G)⁻¹, inv_mem hcT⟩ : Tc) : Tc ⧸ (L f).subgroupOf Tc).out with hσ
  have hlL : ((l : Tc) : G) ∈ L f := Subgroup.mem_subgroupOf.1 l.2
  have e2 : (σ : G) = (c : G)⁻¹ * ((l : Tc) : G) := by rw [hl]; rfl
  obtain ⟨k, hk, ek⟩ := Subgroup.mem_map.1 hlL.2
  have ek' : f * k * f⁻¹ = ((l : Tc) : G) := ek
  refine ⟨(h : G)⁻¹, inv_mem hhΓ, r * σ * f, Set.mem_biUnion hf ⟨((r : G), (σ : G)), ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, rfl⟩, k⁻¹, inv_mem hk, ?_⟩
  rw [e', e2, ← ek']
  group
end GlobalTheory.CompanionTheory.SuppFinTw
