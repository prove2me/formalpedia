-- Prove2me | solution 1 for GlobalTheory.K5.Rel.conj_mem_Gn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:19:19.483052+00:00
-- url     : https://prove2.me/submissions/1dcd843e-3516-4605-a63a-7817e9a64c9a

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_95.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerTowerQqPowLevelEqQ
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Definitions.hex_f7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteGaloisApproximation
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAutAll
import Theorems.hex_55.hex_de.Thm_GlobalTheory_K5_Rel_gal_zeta
import Theorems.hex_29.hex_b1.Thm_GlobalTheory_K5_Rel_gal_qq
import Theorems.hex_4d.hex_ad.Thm_GlobalTheory_KumDlog_mem_Gn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Rel
open GlobalTheory.K5 GlobalTheory.KumDlog
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.Rel
theorem _root_.solution (T : Tower p Ω) (n : ℕ) (g : Gal p Ω) {u : Gal p Ω} (hu : u ∈ Gn T n) :
    g⁻¹ * u * g ∈ Gn T n := by
  obtain ⟨e, he⟩ := gal_zeta T g n
  obtain ⟨f, hf⟩ := gal_qq T g n
  have h1 : u (g (T.ζ n)) = g (T.ζ n) := by rw [he, map_pow, (mem_Gn.1 hu).1]
  have h2 : u (g (T.qq n)) = g (T.qq n) := by
    rw [hf, map_mul, map_pow, (mem_Gn.1 hu).1, (mem_Gn.1 hu).2]
  refine mem_Gn.2 ⟨?_, ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1]; exact g.symm_apply_apply _
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h2]; exact g.symm_apply_apply _
end GlobalTheory.K5.Rel
