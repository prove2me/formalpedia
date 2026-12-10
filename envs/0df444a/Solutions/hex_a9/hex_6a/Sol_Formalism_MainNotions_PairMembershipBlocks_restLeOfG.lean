-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.restLeOfG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T01:47:12.143651+00:00
-- url     : https://prove2.me/submissions/d1eddf04-f0af-4ef4-85cd-f0b807c59f90

import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
import Definitions.hex_87.hex_ef.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_WithThModelLet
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

theorem XX_withTh_aux {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
    (Dt : SignedChainData p O r J)
    (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ) (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m)
    [NeZero J] [NeZero r] (hth : ∀ j i, Dt.th j i ≤ th j i)
    (hthL : ∀ j (m : Fin r), m.val + 2 ≤ r → Dt.thL j m ≤ thL j m)
    (F : MvPolynomial (TL J Dt.nL r × Fin r) (KK O)) (hF : (withTh Dt th thL h).XX F) : Dt.XX F := by
  have eT : (withTh Dt th thL h).trueLet = Dt.trueLet := by
    unfold SignedChainData.trueLet; congr 1; funext x; rcases x with ⟨j, l | m⟩ <;> rfl
  have eM : (withTh Dt th thL h).modelLet = Dt.modelLet := by
    unfold SignedChainData.modelLet; congr 1; funext x; cases x <;> rfl
  have eC : ∀ j i, (withTh Dt th thL h).chainML j i = Dt.chainML j i := by
    intro j i
    have h1 : (withTh Dt th thL h).levToML j = Dt.levToML j := by
      funext v; rcases v with l | m <;> rfl
    unfold SignedChainData.chainML; rw [h1]; rfl
  have eF : ∀ rho G, (withTh Dt th thL h).Fdig rho G = Dt.Fdig rho G := by
    intro rho G
    have h1 : (withTh Dt th thL h).liftVar = Dt.liftVar := by
      funext v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
    have h2 : (withTh Dt th thL h).liftExp = Dt.liftExp := by
      funext mo v; rcases v with ⟨⟨j, l | m⟩, a⟩ <;> rfl
    unfold SignedChainData.Fdig
    rw [h1, h2]
    rfl
  have mono : ∀ (x : WithTop ℤ) (a b : ℝ), a ≤ b → geZ x b → geZ x a :=
    fun x a b hab hb k hk => le_trans hab (hb k hk)
  obtain ⟨k1, k2, k3⟩ := hF
  refine ⟨k1, fun rho j i => ?_, fun j m hm => ?_⟩
  · refine mono _ _ _ (hth j i) ?_
    rw [← eM, ← eC j i, ← eF rho F]
    exact k2 rho j i
  · refine mono _ _ _ (hthL j m hm) ?_
    rw [← eT]
    exact k3 j m hm

theorem withTh_normE_aux {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
    (Dt : SignedChainData p O r J)
    (th : ∀ j, Fin (Dt.nch j) → ℝ) (thL : ZMod J → Fin r → ℝ) (h : ∀ j (m : Fin r), m.val + 2 ≤ r → 0 < thL j m)
    (K : ℕ) [NeZero K] [NeZero J] : normE p K (withTh Dt th thL h) = normE p K Dt := by
  have ht : (withTh Dt th thL h).trueLet = Dt.trueLet := by
    unfold SignedChainData.trueLet; congr 1; funext x; rcases x with ⟨j, l | m⟩ <;> rfl
  unfold normE; rw [ht]; rfl

theorem solution : RestLeOfG := by
  intro sc sL p n' r K m _ _ _ O _ _ _ hk Fr deg Y N₁ G' cP F hG J _ Dt dPl dNo ka hT rho e he nu
  obtain ⟨h1, h2, h3, hd, h5, h6, h7, h8, h9⟩ := hT
  set mS := mStar p Fr (r + K) N₁ (p ^ G') cP
  let thS : ∀ j, Fin (Dt.nch j) → ℝ := fun j i =>
    thStar Fr p deg Y (r + K) mS Dt.nL K ka j i.val - sc * slU Fr p deg Y (r + K) Dt.nL j i.val
  let thL' : ZMod J → Fin r → ℝ := fun j mm =>
    if mm.val + 2 ≤ r then
      thStar Fr p deg Y (r + K) mS Dt.nL K ka j (Dt.nL j + (r - 1 - mm.val)) -
        sL * slU Fr p deg Y (r + K) Dt.nL j (Dt.nL j + (r - 1 - mm.val))
    else Dt.thL j mm
  have hle8 : ∀ j i, Dt.th j i ≤ thS j i := by
    intro j i; have := h8 j i; simp only [sub_zero] at this; exact this
  have hle9 : ∀ j (mm : Fin r), mm.val + 2 ≤ r → Dt.thL j mm ≤ thL' j mm := by
    intro j mm hmm; have := h9 j mm hmm; simp only [sub_zero] at this
    simp only [thL', if_pos hmm]; exact this
  have hpos : ∀ j (mm : Fin r), mm.val + 2 ≤ r → 0 < thL' j mm := fun j mm hmm =>
    lt_of_lt_of_le (Dt.thL_pos j mm hmm) (hle9 j mm hmm)
  have hTG : TwistedSubstitutionGrowthBound Fr p deg Y (r + K) mS K sc sL (withTh Dt thS thL' hpos) dPl ka := by
    refine ⟨h1, h2, h3, hd, h5, h6, h7, fun j i => rfl, fun j mm hmm => ?_⟩
    show thL' j mm = _
    simp only [thL', if_pos hmm]
    rfl
  have he' : IsJProj (normE p K (withTh Dt thS thL' hpos)) {fun i => ka i.1 i.2.val} e := by
    rw [withTh_normE_aux]; exact he
  exact XX_withTh_aux Dt thS thL' hpos hle8 hle9 _ (hG J (withTh Dt thS thL' hpos) dPl dNo ka hTG rho e he' nu)
