-- Prove2me | solution 1 for UpperTheory.V.KH.shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:21:39.162443+00:00
-- url     : https://prove2.me/submissions/daf4648f-284b-43e5-a1a3-69ba72f84a9a

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
import Definitions.hex_4a.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsStep
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_a8.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImageRep
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Definitions.hex_1b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Imports
import Definitions.hex_9d.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_L1MapDomainLeAndL1FaceDSingleLe
import Definitions.hex_03.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_LogLeExp
import Theorems.hex_96.hex_f0.Thm_UpperTheory_Reformulated_B_Qf15_torsStep
import Theorems.hex_3d.hex_73.Thm_UpperTheory_V_KH_base
import Theorems.hex_9f.hex_73.Thm_UpperTheory_V_KH_imageRep
import Theorems.hex_75.hex_bc.Thm_UpperTheory_V_KH_les
import Theorems.hex_04.hex_6b.Thm_UpperTheory_V_KH_permCard
import Theorems.hex_62.hex_81.Thm_UpperTheory_V_KH_torsStep
import Theorems.hex_80.hex_bf.Thm_UpperTheory_V_KH_transport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.KH
namespace UpperTheory.V.KH
theorem _root_.solution (G : Type) [Group G] (A s b : ℕ) (hs : 1 ≤ s) (hb : 1 ≤ b) (m : ℕ) :
    ∀ (X : ℕ → Type) [∀ p, MulAction G (X p)]
      (d : ∀ p, permRep G (X (p + 1)) ⟶ permRep G (X p)) (M : Rep ℤ G) (e : permRep G (X 0) ⟶ M),
      Function.Surjective e.hom → Function.Exact (d 0).hom e.hom →
      (∀ p, p < m → Function.Exact (d (p + 1)).hom (d p).hom) →
      (∀ p, p ≤ m → OrbLe G (X p) A) → (∀ p, p ≤ m → StabLe G (X p) s) →
      (∀ y : X (m + 1), l1 ((d m).hom (Finsupp.single y 1)) ≤ b) →
      TorsLe (groupHomology M m) (bound m A s b) := by
  induction m with
  | zero =>
    intro X _ d M e he h0 _ ho _ hl
    have := base G (X 0) (X 1) M e (d 0).hom.toLinearMap A b he h0 (ho 0 le_rfl) hb hl
    simpa [bound] using this
  | succ m ih =>
    intro X _ d M e he h0 hx ho hst hl
    obtain ⟨K, p, i, hp, hi, hpi, hie⟩ := imageRep G _ _ _ (d 0) e h0
    have h1 : Function.Exact (d 1).hom p.hom := by
      intro y
      rw [← hx 0 (Nat.succ_pos m) y, ← hpi y]
      constructor
      · intro h; rw [h, map_zero]
      · intro h; exact hi (by rw [h, map_zero])
    have hK := ih (fun q => X (q + 1)) (fun q => d (q + 1)) K p hp h1
      (fun q hq => hx (q + 1) (by omega)) (fun q hq => ho (q + 1) (by omega))
      (fun q hq => hst (q + 1) (by omega)) hl
    have hC := permCard G s m A (X 0) (ho 0 (by omega)) (hst 0 (by omega)) hs
    obtain ⟨u, v, huv⟩ := (les G _ _ _ i e hi hie he m).2
    refine transport.2.2.1 _ _ _ ?_ (torsStep _ _ _ u v _ _ huv hC hK)
    unfold bound
    rw [mul_left_comm, ← pow_add]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs ?_)
    have : s ^ m ≤ s ^ (m + 1) := Nat.pow_le_pow_right hs (by omega)
    have h2 := Nat.mul_le_mul_left (m * A) this
    nlinarith
end UpperTheory.V.KH
