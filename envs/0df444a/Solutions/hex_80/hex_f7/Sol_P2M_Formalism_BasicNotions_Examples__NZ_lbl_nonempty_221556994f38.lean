-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_lbl_nonempty_221556994f38
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:36.926483+00:00
-- url     : https://prove2.me/submissions/d7a1b243-c5fe-42f2-a7d9-d9b0ef695652

import Definitions.hex_d6.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeF
import Definitions.hex_f8.hex_c8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeG
import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_56.hex_9e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_exists_good_8aff834fa90b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (ht : THyp H) (p : ℕ) (hp : p.Prime) (h1 : R.r < 2 * p) (h2 : p + 3 ≤ R.r) :
    Nonempty (Lbl H) := by
  have hd : ∀ k, H.QS * H.q * H.d ∣ H.g k - 1 := fun k => by
    have h := Nat.div_add_mod (H.g k) (H.QS * H.q * H.d)
    rw [ht.cond k] at h
    exact ⟨H.g k / (H.QS * H.q * H.d), by omega⟩
  have hq2 : H.q ≠ 2 := fun e => by have := H.hyp.2.2.1; omega
  have key := fun k => exists_good (g := H.g k) R.r p H.q hp h1 h2 H.hyp.1 hq2
    (((((dvd_pow_self 2 (by omega)).trans H.tower_dvd : 2 ∣ H.QS).mul_right H.q).mul_right H.d).trans (hd k))
    ((Dvd.intro (H.QS * H.d) (by ring)).trans (hd k))
  choose fA fB h using key
  exact ⟨⟨fA, fB, fun k => (h k).1, fun k => (h k).2.1, fun k => (h k).2.2.1, fun k => (h k).2.2.2⟩⟩
end Formalism.BasicNotions.Examples₂.NZ
