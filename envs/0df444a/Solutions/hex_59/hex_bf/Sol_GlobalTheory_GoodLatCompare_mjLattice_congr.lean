-- Prove2me | solution 1 for GlobalTheory.GoodLatCompare.mjLattice_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:01.018193+00:00
-- url     : https://prove2.me/submissions/318281d9-4fd5-4f47-b0de-725c4f45d256

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnipotentLatticeMembership
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCentralIdempotentOfGoodSeriesIdempotent
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_6c.hex_64.Thm_Formalism_IndefR_Arith_FormsL_mem_typeP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLatCompare
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.UnipotentLatticeMembership
variable {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
variable {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
  [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
variable {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
variable {G G' : Type} [Group G] [Fintype G] [Group G'] [Fintype G']
namespace GlobalTheory.GoodLatCompare
theorem _root_.solution (A : FormsL LL Ks WL W G) (A' : FormsL LL Ks WL W G') (e : G' ≃* G)
    (hM : A'.MK = A.MK) (hρ : ∀ g, A'.ρ g = A.ρ (e g)) (hχ : ∀ g, A'.chi g = A.chi (e g))
    (J0 : Subgroup G) (lam0 : J0 →* LLˣ) (J0' : Subgroup G') (lam0' : J0' →* LLˣ)
    (hJ : ∀ g, g ∈ J0' ↔ e g ∈ J0) (hl : ∀ g (h' : g ∈ J0') (h : e g ∈ J0), lam0' ⟨g, h'⟩ = lam0 ⟨e g, h⟩)
    (eC : G → LL) (eC' : G' → LL) (he : ∀ g, eC' g = eC (e g)) :
    MjLattice A' J0' lam0' eC' ↔ MjLattice A J0 lam0 eC := by
  have hT : A'.typeP J0' lam0' = A.typeP J0 lam0 := by
    ext F
    rw [FormsL.mem_typeP, FormsL.mem_typeP]
    constructor
    · rintro h ⟨p, hp⟩
      obtain ⟨q, rfl⟩ := e.surjective p
      have := h ⟨q, (hJ q).2 hp⟩
      rwa [hρ, hχ, hl _ _ hp] at this
    · rintro h ⟨q, hq⟩
      have := h ⟨e q, (hJ q).1 hq⟩
      rw [hρ, hχ, hl _ _ ((hJ q).1 hq)]
      exact this
  have hE : A'.eOp eC' = A.eOp eC := by
    unfold FormsL.eOp
    exact Fintype.sum_equiv e.toEquiv _ _ fun g => by rw [he, hρ, hχ]; rfl
  have hG : A'.good eC' = A.good eC := by unfold FormsL.good; rw [hE]
  have hW : A'.Wgood J0' lam0' eC' = A.Wgood J0 lam0 eC := by unfold FormsL.Wgood; rw [hT, hG]
  have hMj : A'.Mj J0' lam0' eC' = A.Mj J0 lam0 eC := by unfold FormsL.Mj FormsL.Mall; rw [hT, hG, hM]
  unfold MjLattice MjLatticeIn IsCoord FormsL.Mcoord
  rw [hW, hMj]
end GlobalTheory.GoodLatCompare
