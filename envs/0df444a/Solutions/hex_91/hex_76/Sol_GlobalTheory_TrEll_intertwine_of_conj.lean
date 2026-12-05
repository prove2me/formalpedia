-- Prove2me | solution 1 for GlobalTheory.TrEll.intertwine_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:19:17.915477+00:00
-- url     : https://prove2.me/submissions/6db34f5b-f5f1-4b5c-b80a-2d1936c1ddc4

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_b6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElements
import Theorems.hex_3d.hex_16.Thm_GlobalTheory_TrEll_ha_mat_inv
import Theorems.hex_55.hex_07.Thm_GlobalTheory_TrEll_ha_mat_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrEll
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ} {P : PPol σ r}
  {k : Type} [CommRing k] [Algebra F k]
variable {J : Matrix (Fin n) (Fin n) E}
theorem solution (g a b : HA k σ J) (e : g * a * g⁻¹ = b) :
    ((HA.mat k σ J g : GL (Fin n) (k ⊗[F] E)) : Matrix (Fin n) (Fin n) (k ⊗[F] E)) * HA.mat k σ J a =
      (HA.mat k σ J b : Matrix (Fin n) (Fin n) (k ⊗[F] E)) * HA.mat k σ J g := by
  rw [← e, ha_mat_mul, ha_mat_mul, ha_mat_inv, Units.val_mul, Units.val_mul, mul_assoc _ _ (HA.mat k σ J g).1,
    Units.inv_mul, mul_one]
