-- Prove2me | solution 2 for GlobalTheory.TraceIncl.lattices_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:05:57.216365+00:00
-- url     : https://prove2.me/submissions/3594d014-f980-4da8-9fbe-75c01e8a7770

import Mathlib
import Definitions.hex_27.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodLiftOnto
import Definitions.hex_83.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InjAndRatOfLi
import Definitions.hex_a6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IpMSelfEqZero
import Definitions.hex_26.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EOpEqAsAlgebraHom
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_07.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralEqSumOfSurjective
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueCharIsOfFinOrder
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlDetEqOneOfMemUnip
import Definitions.hex_c8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodFormsCoordinateMapMemOfLiftsMem
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaKernelFiniteAdelicLawsStatement
import Definitions.hex_3c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemRangeSrcForm
import Theorems.hex_6a.hex_00.Thm_GlobalTheory_TraceIncl_lvlNab_isLattice
import Theorems.hex_3d.hex_27.Thm_GlobalTheory_TraceIncl_HidaSetting_thetaTuple_le
import Theorems.hex_ec.hex_d5.Thm_GlobalTheory_TraceIncl_HidaSetting_theta_mem_span
import Theorems.hex_4b.hex_ed.Thm_GlobalTheory_TraceIncl_HidaSetting_theta_mem_typeP
import Theorems.hex_8c.hex_61.Thm_GlobalTheory_TraceIncl_mem_Zg_iff
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_97.hex_17.Thm_Formalism_L2_DIV_idempotent_central
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8b.hex_7e.Thm_GlobalTheory_FormTies_ProductsShort_mem
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_f1.hex_7e.Thm_GlobalTheory_LevelForms_eOp_idem_comm
import Theorems.hex_63.hex_38.Thm_GlobalTheory_Mass_FiniteClasses_of_le
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
import Theorems.hex_a2.hex_4c.Thm_GlobalTheory_OnTies_OnTie_e_eOp
import Theorems.hex_61.hex_89.Thm_GlobalTheory_OnTies_toForms_bijective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Lev GlobalTheory.OnTies
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling GlobalTheory.PresBasic
open GlobalTheory GlobalTheory.TraceIncl
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Bs : DefBase D.what₂.LL} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
variable {T : Full D} [inst : Algebra T.J.Q.c.F D.what₂.LL] {R : RealDat D A T.J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
  {h : LawsP T.toTop} {fw : FWTie T.J R κ v₀} {hinj : Function.Injective D.what₂.OtoLL} {EX : ErrX D} {p : ℕ}
  {ι : Fin D.R.m} {wL wF : WeightFamilies.Wt D ((ι : ℕ) + 1)} {nT : ℕ}
  {O : OnObj S P oc} {v : HeightOneSpectrum (𝓞 D.what₂.LL)} {i : Bs.J}
  {z : (Fin (O.nZ i) → D.what₂.LL) ≃ₗ[D.what₂.LL]
    D.what₂.LL ⊗[(recB h.toLawsCore).KO] (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
  {act : P → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι) → (recB h.toLawsCore).Cusp ((ι : ℕ) + 1) (κ ι)}
  {inc : P →* G}
  {ℓ : G → (LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l ≃ₗ[𝓞 D.host.E] LaMod (T.Q.Dw ((ι : ℕ) + 1)) T.Q.l)}
  {U : Subgroup G} {ψ : U →* D.what₂.LLˣ} {ph : ℂ}
  {y : (Fin (O.nX v i) → D.what₂.LL) ≃ₗ[D.what₂.LL] (Fin (srcDim A ι (R.mu v) U ψ) → D.what₂.LL)}
namespace GlobalTheory.TraceIncl
theorem _root_.solution (t : OnTie h fw hinj EX p ι wL wF nT O v i z act inc ℓ U ψ ph y) (ha : ActionPin h fw ι ℓ)
    (hU : U ≤ inc.range) (hχ : ∀ u ∈ U, (R.FW ι).chi u = 1) (hS : HidaSetting R ι (R.mu v)) {s : ℕ}
    (hG : (A.MtCSD ι (R.mu v)).Good s) (hX : ∀ χ ∈ A.X, IsAbsIrrChar χ) (hr : ClassSumRational R ι (R.mu v) U ψ ph)
    (hk : GoodLiftOnto R ι (R.mu v) U ψ ph) :
    IsLatIn (O.Zg i) (O.X₃ v i) ∧ IsLatIn (O.Zg i) (O.Im v i) ∧ O.X₃ v i ≤ O.Im v i := by
  have hb := toForms_bijective h fw ι z
  have hθ := t.θ'_eq hr
  have hM := lvlNab_isLattice ι (R.mu v) U ψ hG
  have hθy : ∀ x, (toForms h fw ι z ∘ₗ O.θ' v i ∘ₗ y.symm.toLinearMap) (y x) = toForms h fw ι z (O.θ' v i x) := fun x =>
    congrArg (fun a => toForms h fw ι z (O.θ' v i a)) (y.symm_apply_apply x)
  have hle : O.X₃ v i ≤ O.Im v i := by
    rw [t.X₃_eq]
    refine Submodule.map_mono fun x hx => ?_
    obtain ⟨m, hm, e⟩ := hS.thetaTuple_le hθ hx
    obtain ⟨m, rfl⟩ := y.surjective m
    exact ⟨m, t.Mt_eq.ge hm, hb.1 ((hθy m).symm.trans e)⟩
  have hfg : (O.Im v i).FG := by
    refine Submodule.FG.map _ (Submodule.FG.map _ ?_)
    rw [t.Mt_eq]
    have e := Submodule.comap_equiv_eq_map_symm (y.restrictScalars (𝓞 D.what₂.LL))
      ((A.MtCSD ι (R.mu v)).lvlNab (A.leftGroupActionLift ι (R.mu v)) U ψ)
    exact e.symm ▸ hM.fg.map _
  have h1 : Submodule.span D.what₂.LL (O.Im v i : Set (Fin (O.nZ i) → D.what₂.LL)) ≤ O.Zg i := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨m, -, rfl⟩, rfl⟩
    refine (mem_Zg_iff t ha hU hχ _).2 ?_
    change toForms h fw ι z (O.e i (O.θ' v i m)) ∈ _
    rw [t.e_eOp, ← hθy]
    refine ⟨fun u => ?_, _, rfl⟩
    have hc := idempotent_central _ _ A.X hX
    have e := LinearMap.congr_fun ((LevelForms.eOp_idem_comm (R.FW ι) _ hc.1 hc.2).2 u)
      ((toForms h fw ι z ∘ₗ O.θ' v i ∘ₗ y.symm.toLinearMap) (y m))
    rw [LinearMap.comp_apply, LinearMap.comp_apply _ ((R.FW ι).eOp _), hS.theta_mem_typeP hθ (y m) u, map_smul] at e
    exact e.symm
  have h2 : O.Zg i ≤ Submodule.span D.what₂.LL (O.X₃ v i : Set (Fin (O.nZ i) → D.what₂.LL)) := by
    intro x hx
    obtain ⟨m, e⟩ := hk _ hθ ((mem_Zg_iff t ha hU hχ x).1 hx)
    obtain ⟨m, rfl⟩ := y.surjective m
    rw [LinearMap.comp_apply, hθy, ← t.e_eOp] at e
    rw [← hb.1 e]
    have h3 : ∀ b ∈ Submodule.span D.what₂.LL (thetaTuple R ι U ψ ph (R.mu v) : Set (Fin (R.nW ι) → D.what₂.LL)),
        ∀ a, toForms h fw ι z a = b → O.e i a ∈ Submodule.span D.what₂.LL (O.X₃ v i : Set (Fin (O.nZ i) → D.what₂.LL)) := by
      intro b hb'
      induction hb' using Submodule.span_induction with
      | mem b hb' => exact fun a e => Submodule.subset_span (t.X₃_eq.ge ⟨a, by subst e; exact hb', rfl⟩)
      | zero => exact fun a e => by rw [hb.1 (e.trans (map_zero _).symm), map_zero]; exact Submodule.zero_mem _
      | add b c _ _ ib ic =>
        intro a e
        obtain ⟨b, rfl⟩ := hb.2 b
        obtain ⟨c, rfl⟩ := hb.2 c
        rw [hb.1 (e.trans (map_add _ _ _).symm), map_add]
        exact Submodule.add_mem _ (ib _ rfl) (ic _ rfl)
      | smul r b _ ib =>
        intro a e
        obtain ⟨b, rfl⟩ := hb.2 b
        rw [hb.1 (e.trans (map_smul _ _ _).symm), map_smul]
        exact Submodule.smul_mem _ _ (ib _ rfl)
    refine h3 _ ?_ _ (hθy m).symm
    have h4 : Submodule.span D.what₂.LL ((A.MtCSD ι (R.mu v)).lvlNab (A.leftGroupActionLift ι (R.mu v)) U ψ : Set (Fin _ → D.what₂.LL)) ≤
        (Submodule.span D.what₂.LL (thetaTuple R ι U ψ ph (R.mu v) : Set (Fin (R.nW ι) → D.what₂.LL))).comap
          (toForms h fw ι z ∘ₗ O.θ' v i ∘ₗ y.symm.toLinearMap) :=
      Submodule.span_le.2 fun m hm => hS.theta_mem_span hθ hm
    exact h4 (hM.span_eq_top.ge trivial)
  haveI : IsNoetherian (𝓞 D.what₂.LL) (O.Im v i) := isNoetherian_of_fg_of_noetherian _ hfg
  exact ⟨⟨hfg.of_le hle, le_antisymm ((Submodule.span_mono hle).trans h1) h2⟩,
    ⟨hfg, le_antisymm h1 (h2.trans (Submodule.span_mono hle))⟩, hle⟩
end GlobalTheory.TraceIncl
