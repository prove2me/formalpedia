-- Prove2me | solution 1 for GlobalTheory.RoadE.ConjLat.mem_nlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:23:34.477468+00:00
-- url     : https://prove2.me/submissions/939d0b3d-f9d5-4afe-995d-839507e2a0d1

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTrSelf
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_0e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeDecompositionOfIdeleApprox
import Definitions.hex_af.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.HilbFam GlobalTheory.WpFam GlobalTheory.QFam ReciprocityTheory.ChartRestriction.L1
open scoped UpperHalfPlane nonZeroDivisors Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.RoadE GlobalTheory.RoadE.ConjLat
namespace GlobalTheory.RoadE.ConjLat
theorem _root_.solution {E : Type} [Field E] [NumberField E] (c : Ideal (OF E)) (y : (Af E)ˣ) {n : ℕ} (hn : 0 < n) (e : E) :
    (∃ y' ∈ lattice c y, (n : E) * y' = e) ↔
      algebraMap E (Af E) e * algebraMap E (Af E) (n : E)⁻¹ * ((y⁻¹ : (Af E)ˣ) : Af E) ∈ hatO c := by
  have hn' : (n : E) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← map_mul]
  constructor
  · rintro ⟨y', h, rfl⟩
    rwa [mul_comm (n : E), mul_inv_cancel_right₀ hn']
  · intro h
    exact ⟨e * (n : E)⁻¹, h, by field_simp⟩
end GlobalTheory.RoadE.ConjLat
