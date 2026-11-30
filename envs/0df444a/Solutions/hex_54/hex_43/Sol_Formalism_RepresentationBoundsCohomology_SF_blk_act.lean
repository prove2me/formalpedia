-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SF.blk_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:53:09.788233+00:00
-- url     : https://prove2.me/submissions/4fa08620-df6d-4c28-9767-391e1e9c9a27

import Definitions.hex_09.hex_54.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_ChainWithExtensionOfSplit
import Definitions.hex_ab.hex_65.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_SurjectionOfRankOneIdempotent
import Definitions.hex_51.hex_ee.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_RealDisplayProofs_IdempotentRankOneAtPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SF
open Formalism.NG Formalism.TruncatedSeriesCounting.TruncatedSeriesCountingIdentities Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.ringDataObjects
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {X d G : Type}
  [Fintype d] [DecidableEq d] [Group G] {t : ℕ} {bl : d → Fin (t + 1)} {T : Subalgebra O (X → O)}
  {r₀ : G →* (X → Matrix d d O)} {π : X} {χ₁ ε : G →* Oˣ} {g₀ : G} {eB e₁ s : X → Matrix d d O}
  {D : RingData O X d G t bl}
namespace Formalism.RepresentationBoundsCohomology.SF
theorem _root_.solution (hP : PrimHyp O T r₀ π bl χ₁ ε) (hD : RingDef O T r₀ π χ₁ ε g₀ eB e₁ s D)
    [∀ k, IsScalarTower D.T' D.R' (blockRestrictedRepresentationType bl D.ρk k)] (c : Fin (t + 1)) (hc : c ≠ 0) (g : G)
    (m : blockRestrictedRepresentationType bl D.ρk c) :
    uElt D.r D.χ g • m = ((((ε g) ^ ((c : ℕ) - 1))⁻¹ : Oˣ) : O) • m := by
  obtain ⟨-, -, -, -, hpπ, -, hr, -, -, -, hTB, hχ, -, -, -, -, hρπ, hρk, -⟩ := hD
  obtain ⟨-, -, -, -, hc1, hdiag⟩ := hP
  have hι : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O _
  have hρr : D.ρπ (D.r g) = r₀ g π := by
    ext i j
    apply hι
    have h := congrFun (congrFun (hρπ (D.r g)) i) j
    rw [hr, hpπ] at h
    exact h
  have hs : Subsingleton {a // bl a = c} :=
    Fintype.card_le_one_iff_subsingleton.mp (le_of_eq (hc1 c hc))
  have hra : D.r g • m = ((χ₁ g : O) * (((ε g)⁻¹ ^ ((c : ℕ) - 1) : Oˣ) : O)) • m := by
    funext i
    show ∑ j, D.ρk c (D.r g) i j • (m j : KO O) =
      ((χ₁ g : O) * (((ε g)⁻¹ ^ ((c : ℕ) - 1) : Oˣ) : O)) • (m i : KO O)
    rw [Fintype.sum_subsingleton _ i, ← hρk, hρr]
    show (r₀ g π i.1 i.1) • (m i : KO O) = _
    rw [hdiag g i.1 (by rw [i.2]; exact hc), i.2]
  have hχinv : ((((D.χ g)⁻¹ : (D.T')ˣ) : D.T') : D.X' → O) D.π' = (((χ₁ g)⁻¹ : Oˣ) : O) := by
    have h1 : (((D.χ g)⁻¹ : (D.T')ˣ) : D.T') * ((D.χ g : (D.T')ˣ) : D.T') = 1 := Units.inv_mul _
    have h2 : ((((D.χ g)⁻¹ : (D.T')ˣ) : D.T') : D.X' → O) D.π' *
        (((D.χ g : (D.T')ˣ) : D.T') : D.X' → O) D.π' = 1 :=
      congrArg (fun f : D.T' => (f : D.X' → O) D.π') h1
    rw [hχ] at h2
    exact Units.eq_inv_of_mul_eq_one_right h2
  show ((((D.χ g)⁻¹ : (D.T')ˣ) : D.T') • D.r g) • m = _
  rw [smul_assoc, hTB, hχinv, hra, smul_smul, ← mul_assoc, Units.inv_mul, one_mul, inv_pow]
end Formalism.RepresentationBoundsCohomology.SF
