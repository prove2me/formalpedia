-- Prove2me | solution 1 for UpperTheory.V.KH.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:35:26.872101+00:00
-- url     : https://prove2.me/submissions/f06062ce-b061-4244-9bbb-f449fbf201cb

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_c4.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Transport
import Definitions.hex_4a.hex_4c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_TorsStep
import Definitions.hex_1e.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_GroupHomologyLongExact
import Definitions.hex_a8.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_ImageRep
import Definitions.hex_fa.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_PermCard
import Definitions.hex_1b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_Imports
import Definitions.hex_9d.hex_f8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_L1MapDomainLeAndL1FaceDSingleLe
import Definitions.hex_03.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_LogLeExp
import Theorems.hex_95.hex_a0.Thm_UpperTheory_V_KH_shift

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
theorem _root_.solution (G : Type) [Group G] (X : ℕ → Type) [∀ p, MulAction G (X p)] (C : PermCx G X)
    (m A s b : ℕ) (hs : 1 ≤ s) (hb : 1 ≤ b) (hx : C.ExactTo m)
    (ho : ∀ p, p ≤ m → OrbLe G (X p) A) (hst : ∀ p, p ≤ m → StabLe G (X p) s)
    (hl : ∀ y : X (m + 1), l1 (C.d m (Finsupp.single y 1)) ≤ b) :
    TorsLe (HZ G m) (bound m A s b) :=
  shift G A s b hs hb m X
    (fun p => Rep.ofHom ⟨C.d p, fun g => LinearMap.ext fun f => C.d_equiv p g f⟩)
    (Rep.trivial ℤ G ℤ) (Rep.ofHom ⟨C.ε, fun g => LinearMap.ext fun f => C.ε_equiv g f⟩)
    hx.1 hx.2.1 hx.2.2 ho hst hl
end UpperTheory.V.KH
