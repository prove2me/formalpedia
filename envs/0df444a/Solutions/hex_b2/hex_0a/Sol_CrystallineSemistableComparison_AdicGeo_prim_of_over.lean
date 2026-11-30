-- Prove2me | solution 1 for CrystallineSemistableComparison.AdicGeo.prim_of_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:23:41.777516+00:00
-- url     : https://prove2.me/submissions/b3d9a0e6-59d5-41b0-b2fe-3ac3d9d3dfc0

import Mathlib
import Definitions.hex_15.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtSide
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.AdicGeo
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.AdicGeo
theorem _root_.solution {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] {Y : Scheme.{0}} (f : Y ⟶ Spec (CommRingCat.of Ω))
    (q : ℕ) [NeZero q] : Nonempty (GlobalTheory.EtC.Prim q Γ(Y, ⊤)) := by
  have hdeg : (Polynomial.cyclotomic q Ω).degree ≠ 0 := (Polynomial.degree_cyclotomic_pos q Ω (NeZero.pos q)).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root _ hdeg
  have h0 : Polynomial.aeval ζ (Polynomial.cyclotomic q ℤ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact hζ
  exact ⟨GlobalTheory.EtC.Prim.map ((Scheme.ΓSpecIso (CommRingCat.of Ω)).inv ≫ f.appTop).hom
    ⟨ζ, (Nat.cast_ne_zero.2 (NeZero.ne q)).isUnit, h0⟩⟩
end CrystallineSemistableComparison.AdicGeo
