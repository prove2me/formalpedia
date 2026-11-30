-- Prove2me | solution 1 for GlobalTheory.DepthBound.val_factorial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:34:08.025467+00:00
-- url     : https://prove2.me/submissions/aa40eb92-5a28-400b-8c07-1a42e830e918

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_03.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DofIterSmulDir
import Definitions.hex_72.hex_59.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MapDofIterate
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_6d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValColumnsCongr
import Definitions.hex_ef.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffProdLeadingMinors
import Definitions.hex_16.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinors
import Definitions.hex_ab.hex_23.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SumProdNabValLeadingMinorsOfColumnJets
import Definitions.hex_da.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValLeOfMemSpan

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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.FamGerm
open GlobalTheory GlobalTheory.DepthBound
namespace GlobalTheory.DepthBound
theorem _root_.solution {F : Type} [Field F] (v : AddValuation F (WithTop ℚ)) {p n : ℕ} (hp : p.Prime)
    (hpu : ¬ IsUnit (p : TWO.Ov v)) (hn : n < p) : v (n.factorial : F) = 0 := by
  have h1 : IsCoprime ((n.factorial : ℤ) : TWO.Ov v) ((p : ℤ) : TWO.Ov v) :=
    (Nat.isCoprime_iff_coprime.2 (hp.coprime_factorial_of_lt hn).symm).intCast
  obtain ⟨a, b, hab⟩ := h1
  have h2 : IsUnit ((n.factorial : ℕ) : TWO.Ov v) := by
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with h | h
    · exact_mod_cast isUnit_of_mul_isUnit_right h
    · exact absurd (by exact_mod_cast isUnit_of_mul_isUnit_right h) hpu
  have h3 := TWO.v_unit v h2.unit
  rwa [IsUnit.unit_spec, show (((n.factorial : ℕ) : TWO.Ov v) : F) = n.factorial from
    map_natCast (TWO.Ov v).subtype _] at h3
end GlobalTheory.DepthBound
