-- Prove2me | solution 1 for GlobalTheory.LN.Frames.twistingSheaf_transition_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:16:13.096668+00:00
-- url     : https://prove2.me/submissions/698fddc8-60e8-4175-8768-b8e795c2b640

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Theorems.hex_27.hex_a3.Thm_GlobalTheory_ProjFrac_ev_frac_mul_den


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LN
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
open GlobalTheory.LN.Frames
variable {Z : Scheme.{0}} (G : Over Z) (A : LB Z) (N : ℕ)
namespace GlobalTheory.LN.Frames
theorem _root_.solution (R : Type) [CommRing R] [IsDomain R] :
    (ProjSpace.O1 R 1).g (0 : Fin 2) (1 : Fin 2) ≠ 1 := by
  intro h
  letI := MvPolynomial.gradedAlgebra (σ := Fin (1 + 1)) (R := R)
  let x : Proj (ProjSpace.grading R 1) := ⟨⊥, Ideal.isPrime_bot, fun hle =>
    MvPolynomial.X_ne_zero (R := R) (0 : Fin (1 + 1))
      (hle (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (ProjSpace.X_mem R 1 0)))⟩
  have hx : x ∈ ProjSpace.chart R 1 0 ⊓ ProjSpace.chart R 1 1 :=
    ⟨MvPolynomial.X_ne_zero (R := R) (0 : Fin (1 + 1)), MvPolynomial.X_ne_zero (R := R) (1 : Fin (1 + 1))⟩
  have e := ProjFrac.ev_frac_mul_den (ha := ProjSpace.X_mem R 1 1) (hb := ProjSpace.X_mem R 1 0)
    (hU := (inf_le_left : ProjSpace.chart R 1 0 ⊓ ProjSpace.chart R 1 1 ≤ _)) x hx
  have h' : ProjFrac.frac _ (ProjSpace.chart R 1 0 ⊓ ProjSpace.chart R 1 1) _ _ (ProjSpace.X_mem R 1 1)
      (ProjSpace.X_mem R 1 0) inf_le_left = 1 := congrArg Units.val h
  rw [h', map_one, _root_.one_mul] at e
  haveI := ProjFrac.isPrime_point _ x
  exact absurd (MvPolynomial.X_injective (IsLocalization.injective _
    (Ideal.primeCompl_le_nonZeroDivisors x.asHomogeneousIdeal.toIdeal) e)) (by decide)
end GlobalTheory.LN.Frames
