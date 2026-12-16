-- Prove2me | solution 2 for GlobalTheory.FlagEmb.EigSpread.residueField_frac
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T21:14:23.855031+00:00
-- url     : https://prove2.me/submissions/8e11c607-6084-48c6-8a45-e162325bd8f0

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStalkFactor
import Definitions.hex_06.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineStableTangentBasisStatement
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_e8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDiscreteValuationRingAndFiniteResidueFieldValu
import Definitions.hex_cf.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenImmersionSpMapOfIsDiscreteValuationRing
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_60.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearImage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open ReciprocityTheory.ChartRestriction.G.PullbackSections (IsEigV)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.EigSpread
theorem _root_.solution {R : Type} [CommRing R] (P : Ideal R) [P.IsPrime] (y : P.ResidueField) :
    ∃ r s, algebraMap R P.ResidueField s ≠ 0 ∧ algebraMap R P.ResidueField s * y = algebraMap R P.ResidueField r := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R ⧸ P) y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  have hs : algebraMap (R ⧸ P) P.ResidueField (Ideal.Quotient.mk P s) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have e : ∀ t : R, algebraMap R P.ResidueField t =
      algebraMap (R ⧸ P) P.ResidueField (Ideal.Quotient.mk P t) := fun t =>
    (IsScalarTower.algebraMap_apply R (R ⧸ P) P.ResidueField t)
  refine ⟨r, s, by rw [e]; exact hs, ?_⟩
  rw [e, e, mul_div_cancel₀ _ hs]
