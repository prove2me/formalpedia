-- Prove2me | solution 1 for GlobalTheory.AdaptCongr.not_mem_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:44:32.689902+00:00
-- url     : https://prove2.me/submissions/c892c5ff-6557-4ff1-a318-6ffa93f8b5cc

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_6e.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryCongruentLattice
import Definitions.hex_d2.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAdaptedCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdaptCongr
open GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.Move
namespace GlobalTheory.AdaptCongr
theorem _root_.solution {R : Type} [CommRing R] {I : Ideal R} (hI : I ≠ ⊤) {a b : ℕ} (h : a.Coprime b)
    (hb : (b : R) ∈ I) : (a : R) ∉ I := fun ha => by
  obtain ⟨u, v, huv⟩ := (Nat.Coprime.cast (R := R) h)
  exact hI ((Ideal.eq_top_iff_one _).2 (huv ▸ I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb)))
end GlobalTheory.AdaptCongr
