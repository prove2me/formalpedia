-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.memAtLe_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:45:10.763313+00:00
-- url     : https://prove2.me/submissions/42a08712-78e8-4973-bc6a-17b4b6c24003

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_29.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_UpdDModelLet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords

theorem updD_XX_aux {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
    [NeZero J] [NeZero r]
    (Dt : SignedChainData p O r J) (d : TL J Dt.nL r → ℕ) (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ)
    (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m) (F : MvPolynomial (TL J Dt.nL r × Fin r) (KK O))
    (hF : (updD Dt d th thL h).XX F) : XXg Dt d th thL F := by
  have eT : (updD Dt d th thL h).trueLet = Dt.trueLet := by
    unfold SignedChainData.trueLet; congr 1; funext x; rcases x with ⟨j, l | m⟩ <;> rfl
  have eM : (updD Dt d th thL h).modelLet = Dt.modelLet := by
    unfold SignedChainData.modelLet; congr 1; funext x; cases x <;> rfl
  have eC : ∀ j i, (updD Dt d th thL h).chainML j i = Dt.chainML j i := by
    intro j i
    have h1 : (updD Dt d th thL h).levToML j = Dt.levToML j := by
      funext v; rcases v with l | m <;> rfl
    unfold SignedChainData.chainML; rw [h1]; rfl
  have eF : ∀ rho G, (updD Dt d th thL h).Fdig rho G = Dt.Fdig rho G := by
    intro rho G
    have h1 : (updD Dt d th thL h).liftVar = Dt.liftVar := by
      funext v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
    have h2 : (updD Dt d th thL h).liftExp = Dt.liftExp := by
      funext mo v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
    unfold SignedChainData.Fdig
    rw [h1, h2]
    rfl
  obtain ⟨k1, k2, k3⟩ := hF
  refine ⟨k1, fun rho j i => ?_, fun j m hm => ?_⟩
  · show geZ (valS Dt.modelLet (Dt.chainML j i) (Dt.Fdig rho F)) (th j i)
    rw [← eM, ← eC j i, ← eF rho F]
    exact k2 rho j i
  · have := k3 j m hm
    rw [eT] at this
    exact this

theorem updD_normE_aux {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
    (Dt : SignedChainData p O r J) (d : TL J Dt.nL r → ℕ)
    (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ) (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m)
    (K : ℕ) [NeZero K] [NeZero J] : normE p K (updD Dt d th thL h) = normE p K Dt := by
  have ht : (updD Dt d th thL h).trueLet = Dt.trueLet := by
    unfold SignedChainData.trueLet; congr 1; funext x; rcases x with ⟨j, l | m⟩ <;> rfl
  unfold normE; rw [ht]; rfl

theorem solution (sc sL : ℝ) (loss : ℤ → ℕ → ℝ) (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] [NeZero K] (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (deg : Fin n' → ℕ)
    (Y : ℝ) (N₁ G' cP : ℕ) (F : MvPolynomial (TV n' (m + 1)) (KK O)) :
    MemAtLe sc sL loss p O hk Fr deg Y N₁ G' cP F ↔
      ∀ (J : ℕ) [NeZero J] (Dt : SignedChainData p O r J), Base Fr p Dt → MemLev sc sL loss p O hk Fr deg Y N₁ G' cP Dt F := by
  constructor
  · intro h J _ Dt hB dPl dNo ka th thL hpos hTh rho e he nu
    have hT : TwistedSubstitutionLossInequality Fr p deg Y (r + K) (mStar p Fr (r + K) N₁ (p ^ G') cP) K sc sL loss
        (updD Dt dPl th thL hpos) dPl ka :=
      ⟨hB.1, hB.2.1, hB.2.2.1, rfl, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2, hTh.1, hTh.2⟩
    have he' : IsJProj (normE p K (updD Dt dPl th thL hpos)) {fun i => ka i.1 i.2.val} e := by
      rw [updD_normE_aux]; exact he
    exact updD_XX_aux Dt dPl th thL hpos _ (h J (updD Dt dPl th thL hpos) dPl dNo ka hT rho e he' nu)
  · intro h J _ Dt dPl dNo ka hT rho e he nu
    obtain ⟨h1, h2, h3, hd, h5, h6, h7, h8, h9⟩ := hT
    have := h J Dt ⟨h1, h2, h3, h5, h6, h7⟩ dPl dNo ka Dt.th Dt.thL Dt.thL_pos ⟨h8, h9⟩ rho e he nu
    subst hd
    exact this
