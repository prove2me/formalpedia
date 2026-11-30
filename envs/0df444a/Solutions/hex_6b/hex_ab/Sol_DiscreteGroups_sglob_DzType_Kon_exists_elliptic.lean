-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.exists_elliptic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:01:57.626952+00:00
-- url     : https://prove2.me/submissions/409b2e87-2225-4b31-828c-6049f1f9a1b7

import Mathlib
import Definitions.hex_eb.hex_de.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKOrb
import Definitions.hex_17.hex_59.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsElliptic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.Published
open scoped IntermediateField
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution [FiniteDimensional (ZMod g) K] (hfr : Module.finrank (ZMod g) K = n) (z : Kˣ)
    (hz : (minpoly (ZMod g) (z : K)).natDegree = n) :
    ∃ y : Gn g n, Irreducible (y : Mt g n).charpoly ∧ aeval (z : K) (y : Mt g n).charpoly = 0 := by
  let b : Module.Basis (Fin n) (ZMod g) K := Module.finBasisOfFinrankEq (ZMod g) K hfr
  let L := Algebra.leftMulMatrix b
  refine ⟨Units.map (L : K →* Matrix (Fin n) (Fin n) (ZMod g)) z, ?_⟩
  have hy : ((Units.map (L : K →* Matrix (Fin n) (Fin n) (ZMod g)) z : Gn g n) : Mt g n) = L (z : K) := rfl
  rw [hy]
  have hc : aeval (z : K) (L (z : K)).charpoly = 0 := by
    have h1 := Matrix.aeval_self_charpoly (L (z : K))
    rw [aeval_algHom_apply] at h1
    exact Algebra.leftMulMatrix_injective b (h1.trans (map_zero L).symm)
  have hint : IsIntegral (ZMod g) (z : K) := Algebra.IsIntegral.isIntegral _
  have hdvd := minpoly.dvd (ZMod g) (z : K) hc
  have heq : (L (z : K)).charpoly = minpoly (ZMod g) (z : K) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (Matrix.charpoly_monic _) hdvd
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hz])
  rw [heq]
  exact ⟨minpoly.irreducible hint, minpoly.aeval _ _⟩
end DiscreteGroups.sglob.DzType.Kon
