-- Prove2me | solution 1 for Formalism.L2.Col.Deco.Ok.card_Lsh_quot_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T07:40:55.640023+00:00
-- url     : https://prove2.me/submissions/b9a0485e-9ec0-44a6-b1fb-dd9041ae14c8

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_05.hex_7d.Thm_Formalism_L2_Col_card_quot_conjP
import Theorems.hex_2d.hex_a1.Thm_Formalism_L2_Col_Deco_Ok_Lsh_quot_L
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.Ok
theorem _root_.solution {d : Deco E n ST SG} (hd : d.Ok)
    (hc : ∀ P Q : ST, Q.1 ≠ conjPrime₂ P.1) :
    Nat.card (d.Lsh ⧸ d.L.submoduleOf d.Lsh) = ∏ P : ST, Nat.card (𝓞 E ⧸ P.1.asIdeal) ^ 2 := by
  obtain ⟨ε⟩ := hd.Lsh_quot_L hc
  rw [Nat.card_congr ε.toEquiv, Nat.card_prod, Nat.card_pi, Nat.card_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [card_quot_conjP, sq]
end Deco.Ok
end Formalism.L2.Col
