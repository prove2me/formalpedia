-- Prove2me | solution 1 for GlobalTheory.KeepOrth.exists_poly_lap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:14:05.835537+00:00
-- url     : https://prove2.me/submissions/10886bdf-a785-4678-8f1c-0d20e5a6323e

import Mathlib
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_62.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLaplacianPolynomialKillsHarishChandraFinit
import Definitions.hex_cd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaplacianPolynomialKernelOfPolynomialLaplacian
import Definitions.hex_47.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyMaximalCompactCasimirKillsKType
import Definitions.hex_a3.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpGLImageBallMemNhds
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualInfinitesimalCharacterRegular
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_bf.hex_07.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PetEqZeroOfOrthogonal
import Theorems.hex_25.hex_cb.Thm_GlobalTheory_KeepOrth_exists_poly_central
import Theorems.hex_4f.hex_97.Thm_GlobalTheory_KeepOrth_exists_kTypes
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_CasCentre_cas_Eop_mem_Zalg
import Theorems.hex_87.hex_16.Thm_GlobalTheory_CommutingPoly_exists_poly_annihilates_linear_combination
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_8a.hex_ce.Thm_GlobalTheory_CuspRep_Zalg_mul_lie
import Theorems.hex_11.hex_16.Thm_GlobalTheory_HCAlpha_lapOp_eq_casKOp_add_cas
import Theorems.hex_37.hex_c3.Thm_GlobalTheory_HCKTypes_exists_casK_poly
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_3d.hex_41.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_refl
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_d4.hex_10.Thm_P2M_GlobalTheory_GLPoly_commute_casKOp__71d6a316bd5f
import Theorems.hex_eb.hex_43.Thm_P2M_GlobalTheory_GLPoly_commute_cas__8a1f32694d3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.Petersson Formalism.L2.Host
open Filter Topology GlobalTheory.HCAlpha GlobalTheory.ExpDeriv
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.KeepOrth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.KeepOrth
theorem _root_.solution {f : Sm E a} (h : IsAutForm f) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ Polynomial.aeval (lapOp E a) p f = 0 := by
  obtain ⟨W, hW, hK⟩ := exists_kTypes h
  obtain ⟨q, hq0, hq⟩ := GlobalTheory.HCKTypes.exists_casK_poly E a W hW
  choose r hr0 hr using fun τ : E →+* ℂ => exists_poly_central h (GlobalTheory.CasCentre.cas_Eop_mem_Zalg E a τ)
  let A : Option (E →+* ℂ) → Module.End ℂ (Sm E a) := fun o => o.elim (casKOp E a) fun τ => Formalism.REAL.Cas (Eop τ)
  let c : Option (E →+* ℂ) → ℂ := fun o => o.elim 2 fun _ => 4
  let P : Option (E →+* ℂ) → Polynomial ℂ := fun o => o.elim q r
  have hZ : ∀ τ : E →+* ℂ, ∀ X, Commute (Formalism.REAL.Cas (Eop (a := a) τ)) (lie E a X) := fun τ X =>
    GlobalTheory.CuspRep.Zalg_mul_lie E a X _ (GlobalTheory.CasCentre.cas_Eop_mem_Zalg E a τ)
  have hc : ∀ i j, Commute (A i) (A j) := by
    rintro (_ | τ) (_ | τ')
    · exact Commute.refl _
    · exact (GlobalTheory.GLPoly.commute_casKOp' (hZ τ')).symm
    · exact GlobalTheory.GLPoly.commute_casKOp' (hZ τ)
    · exact GlobalTheory.GLPoly.commute_cas' (hZ τ) τ'
  have hP : ∀ i, P i ≠ 0 := by
    rintro (_ | τ)
    · exact hq0
    · exact hr0 τ
  obtain ⟨p, hp0, hp⟩ := GlobalTheory.CommutingPoly.exists_poly_annihilates_linear_combination A hc c P hP
  refine ⟨p, hp0, ?_⟩
  have e : ∑ i, c i • A i = lapOp E a := by
    rw [GlobalTheory.HCAlpha.lapOp_eq_casKOp_add_cas E a, Fintype.sum_option]; rfl
  rw [← e]
  refine hp f ?_
  rintro (_ | τ)
  · exact hq f hK
  · exact hr τ
end GlobalTheory.KeepOrth
