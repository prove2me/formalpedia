-- Prove2me | solution 1 for GlobalTheory.MomT.CosetBar.rat_of_biadd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:27:58.991112+00:00
-- url     : https://prove2.me/submissions/7279737a-790c-4722-aecd-d33d61decf98

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_99.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexNeZeroOfSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetBar
variable {E H : Type} [Field E] [AddCommGroup H] [Module E H]
namespace GlobalTheory.MomT.CosetBar
theorem _root_.solution (ω : H → H → ℝ) (h1 : ∀ x y z, ω (x + y) z = ω x z + ω y z) (h2 : ∀ x y z, ω x (y + z) = ω x y + ω x z)
    (M : AddSubgroup H) (hM : ∀ x ∈ M, ∀ y ∈ M, ∃ n : ℤ, ω x y = n) (hfull : ∀ x : H, ∃ n : ℕ, 0 < n ∧ (n : E) • x ∈ M)
    (x y : H) : ∃ r : ℚ, ω x y = r := by
  obtain ⟨k, hk, hx⟩ := hfull x
  obtain ⟨l, hl, hy⟩ := hfull y
  rw [Nat.cast_smul_eq_nsmul] at hx hy
  obtain ⟨n, hn⟩ := hM _ hx _ hy
  have e1 : ω (k • x) (l • y) = k • ω x (l • y) := map_nsmul (AddMonoidHom.mk' (fun s => ω s (l • y)) fun s t => h1 s t _) k x
  have e2 : ω x (l • y) = l • ω x y := map_nsmul (AddMonoidHom.mk' (fun s => ω x s) fun s t => h2 x s t) l y
  rw [e1, e2, nsmul_eq_mul, nsmul_eq_mul] at hn
  refine ⟨n / (k * l), ?_⟩
  have : (k : ℝ) ≠ 0 := by positivity
  have : (l : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  linarith
end GlobalTheory.MomT.CosetBar
