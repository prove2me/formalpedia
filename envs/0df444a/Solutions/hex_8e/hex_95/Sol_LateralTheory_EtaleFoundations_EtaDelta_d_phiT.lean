-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.EtaDelta.d_phiT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:25.001131+00:00
-- url     : https://prove2.me/submissions/4802e1d6-bf31-4fdb-9103-a760387b056b

import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
import Definitions.hex_4d.hex_57.Def_Development_EtaleCohomology_TateTwists_EtaleAlexanderWhitneyCupLeibnizOfPairing
import Definitions.hex_b9.hex_f2.Def_Development_EtaleCohomology_TateTwists_CupflipEtaDeltaPf
import Theorems.hex_79.hex_9d.Thm_LateralTheory_EtaleFoundations_EtaDelta_phiT_Fm
import Theorems.hex_f0.hex_27.Thm_LateralTheory_EtaleFoundations_EtaDelta_d_Fm
import Theorems.hex_f9.hex_b2.Thm_LateralTheory_EtaleFoundations_EtaDelta_part1
import Theorems.hex_66.hex_b6.Thm_LateralTheory_EtaleFoundations_EtaDelta_part2
import Theorems.hex_b1.hex_7c.Thm_LateralTheory_EtaleFoundations_AWLeib_secmap_zsmul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.KummerTheory.AW LateralTheory.EtaleFoundations.AWLeib
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EtaDelta
variable {R : Type} [CommRing R]
variable {I J K : Cx R} (μ : Pair I J K) {E : Spc} {n m k : ℤ} (hk : n + m = k)
  (α : Cocycle ((chains R).obj E) I n) (β : Cocycle ((chains R).obj E) J m)
namespace LateralTheory.EtaleFoundations.EtaDelta
theorem _root_.solution {N : ℕ} {U : Scheme.{0}} (x : Sx E N U) (s t : ℤ) (hst : s + 1 = t) (z : Pr N) :
    Sec.map (K.d s t) (phiT μ hk α.1 β.1 x s z) =
      ((k.negOnePow : ℤˣ) : ℤ) • Finsupp.linearCombination ℤ (phiT μ hk α.1 β.1 x t)
        (z.d₁ + (-1 : ℤ) ^ z.1 • z.d₂) := by
  obtain ⟨p, r, a, b⟩ := z
  rw [phiT_Fm, secmap_zsmul, d_Fm μ α β U s t hst, smul_add, map_add, smul_add, part1 μ hk α β, part2 μ hk α β]
end LateralTheory.EtaleFoundations.EtaDelta
