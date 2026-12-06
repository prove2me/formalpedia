-- Prove2me | solution 1 for GlobalTheory.ThetaConst.exists_isLevOf_cover
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:30:27.303482+00:00
-- url     : https://prove2.me/submissions/bda74be6-578a-44e0-84f8-4d447252a241

import Mathlib
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FullLinearLevelCoverBaseChangeTorsor
import Definitions.hex_61.hex_44.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalWeilPairingPullbackExistsUnique
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionLinearInSection
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLevWithGeometric
import Theorems.hex_92.hex_61.Thm_GlobalTheory_ThetaConst_exists_isLevWith_cover
import Theorems.hex_5b.hex_55.Thm_GlobalTheory_ThetaConst_isPrimitiveRoot_rootOn
import Theorems.hex_da.hex_a6.Thm_GlobalTheory_ThetaConst_rootOn_pow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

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
open GlobalTheory GlobalTheory.ThetaConst
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.EtaForm
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
theorem solution {k : ℕ} (hk : k ∣ l.M) {S : Type} [CommRing S] [Algebra c.F S] (x0 : Sp S ⟶ Xo.X) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra c.F B) (φ : S →ₐ[c.F] B)
      (ev : LatMod Dw k → (ptO Xo (spMap φ.toRingHom ≫ x0) ⟶ Xo.univ.t.G)),
      φ.toRingHom.FaithfullyFlat ∧ IsLevOf Xo c k (spMap φ.toRingHom ≫ x0) ev := by
  have hk0 : 0 < k := Nat.pos_of_dvd_of_pos hk (by have := l.three_le; omega)
  have hu : IsUnit (k : S) := by
    simpa using (IsUnit.mk0 (k : c.F) (Nat.cast_ne_zero.2 hk0.ne')).map (algebraMap c.F S)
  obtain ⟨B, _, ψ, ev, hψ, hev⟩ :=
    exists_isLevWith_cover Xo hk x0 hu (rootOn_pow c hk S) (isPrimitiveRoot_rootOn c hk)
  letI : Algebra c.F B := (ψ.comp (algebraMap c.F S)).toAlgebra
  exact ⟨B, inferInstance, inferInstance, { ψ with commutes' := fun _ => rfl }, ev, hψ, hk, hev⟩
