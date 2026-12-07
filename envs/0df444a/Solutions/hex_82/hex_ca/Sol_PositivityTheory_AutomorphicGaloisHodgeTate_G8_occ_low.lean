-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.occ_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:51:25.665265+00:00
-- url     : https://prove2.me/submissions/bf56b21a-4d36-4288-aa3a-b286c2d1823b

import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_6c.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open UpperTheory.Gal.Int.Geo GlobalTheory.WeilDeligne GlobalTheory.HeckeGal
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution (hS : CrystallineSemistableComparison.HTSpecB.HTSpecGood) (h5 : LocalMat) (h6 : CoverLow) (h8 : BCTower) (h9 : LocE)
    {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    {H : HTower E} {θ : H.Γ → Qbar l} {w : HeightOneSpectrum (𝓞 E)} {C : Cover H θ (Ow w)} (D : LowData C) (hN : Nice (low D))
    (θ₁ : (low D).Γ → Qbar l) {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (Bw : LocBridge l E Ω Gw O) (τK : E →+* ↥Bw.Kw.1) (hτ : ∀ x, (τK x : Qbar l) = Bw.j (algebraMap E Ω x))
    (hi : ∀ x : Ow w, ‖(τK (x : E) : Qbar l)‖ ≤ 1) (b : ℕ)
    (hb : HOcc (bcAlong (low D) ((ι.toRingHom.comp (algebraMap ↥Bw.Kw.1 (Qbar l))).comp τK)) (fun g => ι (θ₁ g)) b)
    {d : ℕ} (ρ : (Ω ≃ₐ[E] Ω) →* GL (Fin d) (Qbar l)) (hρ : IsMat l (low D) Ω (Qbar l) θ₁ ρ) :
    HTOcc (K := Bw.Kw) (fun σ => (ρ (Bw.e.symm σ : Gw)).val) b := by
  obtain ⟨hops, hloc⟩ := h5 E Ω l (low D) θ₁ hN Gw O Bw τK hτ
  obtain ⟨hNK, ⟨bc⟩⟩ := h8 E _ ℂ τK (ι.toRingHom.comp (algebraMap ↥Bw.Kw.1 (Qbar l))) (low D) hN
  have hocc := h9 l Bw.Kw ι (bcAlong (low D) τK)
    (bcAlong (low D) ((ι.toRingHom.comp (algebraMap ↥Bw.Kw.1 (Qbar l))).comp τK)) (fun g => g) bc θ₁ (fun g => ι (θ₁ g)) b (fun _ => rfl) hNK hops
    (h6 hS E l H θ w C D Bw.Kw τK hi) hb d _ (hloc d ρ hρ)
  have e : ∀ σ : ↥(GK Bw.Kw), (IntermediateField.fixingSubgroupEquiv Bw.Kw.1).symm
      (IntermediateField.fixingSubgroupEquiv Bw.Kw.1 σ) = σ := fun σ => MulEquiv.symm_apply_apply _ σ
  obtain ⟨S, z, hz, h⟩ := hocc
  refine ⟨S, z, hz, fun σ hσ => ?_⟩
  have := h σ hσ
  beta_reduce at this
  rw [e σ] at this
  exact this
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
