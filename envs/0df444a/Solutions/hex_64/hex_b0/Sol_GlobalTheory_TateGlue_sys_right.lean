-- Prove2me | solution 1 for GlobalTheory.TateGlue.sys_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:10:39.285524+00:00
-- url     : https://prove2.me/submissions/72fcd613-4fb7-4e41-9829-549f145cbaa5

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_6e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordsOfGenericPoint
import Theorems.hex_38.hex_06.Thm_GlobalTheory_TateGlue_glue_pow_right
import Theorems.hex_94.hex_48.Thm_GlobalTheory_TateGlue_cop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.TateGlue
namespace GlobalTheory.TateGlue
theorem _root_.solution {G : Type} [CommGroup G] {p : ℕ} (hp : p.Prime) {f g : ℕ → G} (hf : ∀ r, f r ^ (p ^ r) = 1)
    (hg : ∀ n, 0 < n → n.Coprime p → g n ^ n = 1) {n : ℕ} (hn : 0 < n) :
    sys p f g n ^ (p ^ n.factorization p) = g (n / p ^ n.factorization p) :=
  glue_pow_right (cop hp hn) (hf _) (hg _ (Nat.ordCompl_pos p hn.ne') (Nat.coprime_ordCompl hp hn.ne').symm)
end GlobalTheory.TateGlue
