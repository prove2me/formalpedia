-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P20.boolean_quasipoint_unique_sector
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:07:33.750846+00:00
-- url     : https://prove2.me/submissions/3c52d366-4125-4bdc-851d-bee1da2a282d

import Definitions.hex_60.hex_88.Def_QAlgorithms_Papers_Independent_Intakethird100_P20

open Set QAlgorithms.Papers.Independent.Intakethird100.P20

universe u

namespace BooleanQuasipointProof

variable {L : Type u} [CompleteLattice L] {perp : L → L}

private theorem perpAntitone (h : IsOrthomodular perp) : Antitone perp := by
  intro a b hab
  calc
    perp b = perp (a ⊔ b) := congrArg perp (sup_eq_right.mpr hab).symm
    _ = perp a ⊓ perp b := (h.1.2.1 a b).2
    _ ≤ perp a := inf_le_left

private theorem relativeSplit (h : IsOrthomodular perp) {p b : L} (hp : p ≤ b) :
    p ⊔ (b ⊓ perp p) = b := by
  have hanti := perpAntitone h hp
  have hs := h.2 (perp p) (perp b) p hanti (le_of_eq (h.1.2.2 p).symm)
  rw [inf_eq_right.mpr hanti, inf_comm (perp p) p, (h.1.1 p).1, sup_bot_eq] at hs
  apply_fun perp at hs
  rw [(h.1.2.1 _ _).1, (h.1.2.1 _ _).2, h.1.2.2 p, h.1.2.2 b] at hs
  exact hs

private theorem leftCoordinate (h : IsOrthomodular perp) {p q b : L}
    (hp : p ≤ b) (hq : q ≤ perp b) : b ⊓ (p ⊔ q) = p := by
  have hzero : b ⊓ q = ⊥ := by
    apply bot_unique
    calc
      b ⊓ q ≤ b ⊓ perp b := inf_le_inf_left b hq
      _ = ⊥ := (h.1.1 b).1
  rw [h.2 b p q hp hq, inf_eq_right.mpr hp, hzero, sup_bot_eq]

private theorem commutesOfSplit (h : IsOrthomodular perp) {p q b : L}
    (hp : p ≤ b) (hq : q ≤ perp b) : LatticeCommutes perp (p ⊔ q) b := by
  have hq' : perp b ⊓ (p ⊔ q) = q := by
    rw [sup_comm p q]
    exact leftCoordinate h hq (by simpa only [h.1.2.2 b] using hp)
  unfold LatticeCommutes
  rw [inf_comm (p ⊔ q) b, inf_comm (p ⊔ q) (perp b), leftCoordinate h hp hq, hq']

private theorem complementOfSplit (h : IsOrthomodular perp) {p q b : L}
    (hp : p ≤ b) (hq : q ≤ perp b) :
    perp (p ⊔ q) = (b ⊓ perp p) ⊔ (perp b ⊓ perp q) := by
  have hbq : b ≤ perp q := by
    simpa only [h.1.2.2 b] using perpAntitone h hq
  have hleft : b ⊓ perp p ≤ perp (p ⊔ q) := by
    rw [(h.1.2.1 p q).2]
    exact le_inf inf_le_right (inf_le_left.trans hbq)
  have hright : perp b ⊓ perp q ≤ perp (p ⊔ q) := by
    rw [(h.1.2.1 p q).2]
    exact le_inf (inf_le_left.trans (perpAntitone h hp)) inf_le_right
  have htop : ((b ⊓ perp p) ⊔ (perp b ⊓ perp q)) ⊔ (p ⊔ q) = ⊤ := by
    calc
      _ = (p ⊔ (b ⊓ perp p)) ⊔ (q ⊔ (perp b ⊓ perp q)) := by ac_rfl
      _ = b ⊔ perp b := by rw [relativeSplit h hp, relativeSplit h hq]
      _ = ⊤ := (h.1.1 b).2
  simpa only [htop, inf_top_eq] using
    (leftCoordinate h (sup_le hleft hright) (le_of_eq (h.1.2.2 (p ⊔ q)).symm))

private theorem commutesSymm (h : IsOrthomodular perp) {a b : L}
    (hab : LatticeCommutes perp a b) : LatticeCommutes perp b a := by
  let p := a ⊓ b
  let q := a ⊓ perp b
  have hp : p ≤ b := inf_le_right
  have hq : q ≤ perp b := inf_le_right
  have ha : a = p ⊔ q := hab
  have hb₁ : b ⊓ a = p := by rw [ha, leftCoordinate h hp hq]
  have hb₂ : b ⊓ perp a = b ⊓ perp p := by
    rw [ha, complementOfSplit h hp hq, leftCoordinate h inf_le_left inf_le_left]
  unfold LatticeCommutes
  rw [hb₁, hb₂, relativeSplit h hp]

private theorem commutesComplement (h : IsOrthomodular perp) {a b : L}
    (hab : LatticeCommutes perp a b) : LatticeCommutes perp (perp a) b := by
  have ha : a = (a ⊓ b) ⊔ (a ⊓ perp b) := hab
  conv_lhs => rw [ha]
  rw [complementOfSplit h inf_le_right inf_le_right]
  exact commutesOfSplit h inf_le_left inf_le_left

private theorem joinSplit {a b c : L}
    (hac : LatticeCommutes perp a c) (hbc : LatticeCommutes perp b c) :
    a ⊔ b = ((a ⊓ c) ⊔ (b ⊓ c)) ⊔ ((a ⊓ perp c) ⊔ (b ⊓ perp c)) := by
  calc
    a ⊔ b = ((a ⊓ c) ⊔ (a ⊓ perp c)) ⊔ ((b ⊓ c) ⊔ (b ⊓ perp c)) :=
      congrArg₂ (· ⊔ ·) hac hbc
    _ = _ := by ac_rfl

private theorem commutesJoin (h : IsOrthomodular perp) {a b c : L}
    (hac : LatticeCommutes perp a c) (hbc : LatticeCommutes perp b c) :
    LatticeCommutes perp (a ⊔ b) c := by
  rw [joinSplit hac hbc]
  exact commutesOfSplit h (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right)

private theorem commutesMeet (h : IsOrthomodular perp) {a b c : L}
    (hac : LatticeCommutes perp a c) (hbc : LatticeCommutes perp b c) :
    LatticeCommutes perp (a ⊓ b) c := by
  have hm := commutesComplement h
    (commutesJoin h (commutesComplement h hac) (commutesComplement h hbc))
  simpa only [(h.1.2.1 (perp a) (perp b)).2, h.1.2.2 a, h.1.2.2 b] using hm

private def PairwiseCommutes (perp : L → L) (S : Set L) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, LatticeCommutes perp a b

private theorem orthoDistCommutes (h : IsOrthomodular perp) {S : Set L}
    (hS : IsSubOrtholattice perp S) (hd : IsDistributiveOn S) : PairwiseCommutes perp S := by
  intro a ha b hb
  have hd' := hd.1 a ha b hb (perp b) (hS.2.2.1 b hb)
  rwa [(h.1.1 b).2, inf_top_eq] at hd'

private theorem existsSector (h : IsOrthomodular perp) {B : Set L}
    (hB : PairwiseCommutes perp B) : ∃ S : Set L, IsBooleanSector perp S ∧ B ⊆ S := by
  classical
  let family : Set (Set L) := {S | PairwiseCommutes perp S}
  have chainUpper : ∀ c ⊆ family, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ T ∈ family, ∀ s ∈ c, s ⊆ T := by
    intro c hc hchain _
    refine ⟨⋃₀ c, ?_, fun s hs x hx => mem_sUnion_of_mem hx hs⟩
    intro a ha b hb
    obtain ⟨A, hA, ha⟩ := mem_sUnion.mp ha
    obtain ⟨D, hD, hb⟩ := mem_sUnion.mp hb
    rcases hchain.total hA hD with hAD | hDA
    · exact hc hD a (hAD ha) b hb
    · exact hc hA a ha b (hDA hb)
  obtain ⟨S, hBS, hS⟩ := zorn_subset_nonempty family chainUpper B hB
  have hcomm : PairwiseCommutes perp S := hS.1
  have closed : ∀ a : L, (∀ b ∈ S, LatticeCommutes perp a b) → a ∈ S := by
    intro a ha
    have hinsert : insert a S ∈ family := by
      intro x hx y hy
      rcases (show x = a ∨ x ∈ S from mem_insert_iff.mp hx) with hxa | hx
      · subst x
        rcases (show y = a ∨ y ∈ S from mem_insert_iff.mp hy) with hya | hy
        · subst y
          unfold LatticeCommutes
          rw [inf_idem, (h.1.1 a).1, sup_bot_eq]
        · exact ha y hy
      · rcases (show y = a ∨ y ∈ S from mem_insert_iff.mp hy) with hya | hy
        · subst y
          exact commutesSymm h (ha x hx)
        · exact hcomm x hx y hy
    exact hS.2 hinsert (subset_insert a S) (mem_insert a S)
  have hsub : IsSubOrtholattice perp S := by
    refine ⟨closed ⊥ ?_, closed ⊤ ?_, ?_, ?_⟩
    · intro b _
      simp [LatticeCommutes]
    · intro b _
      simpa only [LatticeCommutes, top_inf_eq] using (h.1.1 b).2.symm
    · intro a ha
      exact closed _ (fun b hb => commutesComplement h (hcomm a ha b hb))
    · intro a ha b hb
      exact ⟨closed _ (fun c hc => commutesMeet h (hcomm a ha c hc) (hcomm b hb c hc)),
        closed _ (fun c hc => commutesJoin h (hcomm a ha c hc) (hcomm b hb c hc))⟩
  have hinf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
    intro a ha b hb c hc
    rw [joinSplit (hcomm b hb a ha) (hcomm c hc a ha),
      leftCoordinate h (sup_le inf_le_right inf_le_right) (sup_le inf_le_right inf_le_right),
      inf_comm b a, inf_comm c a]
  have hdist : IsDistributiveOn S := by
    refine ⟨hinf, ?_⟩
    intro a ha b hb c hc
    have hp := hsub.2.2.1
    have hd := congrArg perp (hinf (perp a) (hp a ha) (perp b) (hp b hb) (perp c) (hp c hc))
    simpa only [(h.1.2.1 _ _).1, (h.1.2.1 _ _).2, h.1.2.2] using hd
  refine ⟨S, ⟨hsub, hdist, ?_⟩, hBS⟩
  intro T hT hd hST
  exact Subset.antisymm (hS.2 (orthoDistCommutes h hT hd) hST) hST

private theorem decidesInSector (h : IsOrthomodular perp) {B S : Set L}
    (hB : IsBooleanQuasipoint perp B) (hS : IsBooleanSector perp S) (hBS : B ⊆ S)
    {a : L} (ha : a ∈ S) : a ∈ B ∨ perp a ∈ B := by
  classical
  have hcomm := orthoDistCommutes h hS.1 hS.2.1
  have hgen (d : L) (hd : d ∈ S) (hproper : ∀ b ∈ B, b ⊓ d ≠ ⊥) : d ∈ B := by
    let C : Set L := {x ∈ S | ∃ b ∈ B, b ⊓ d ≤ x}
    have hBC : B ⊆ C := fun b hb => ⟨hBS hb, b, hb, inf_le_left⟩
    have hC : IsBooleanFilterBase perp C := by
      refine ⟨⟨hB.1.1.1.mono hBC, ?_, ?_⟩, ?_⟩
      · rintro ⟨_, b, hb, hbd⟩
        exact hproper b hb (bot_unique hbd)
      · rintro x ⟨hx, b, hb, hbd⟩ y ⟨hy, c, hc, hcd⟩
        obtain ⟨e, he, heb, hec⟩ := hB.1.1.2.2 b hb c hc
        refine ⟨e ⊓ d, ⟨(hS.1.2.2.2 e (hBS he) d hd).1, e, he, le_rfl⟩, ?_, ?_⟩
        · exact (inf_le_inf_right d heb).trans hbd
        · exact (inf_le_inf_right d hec).trans hcd
      · rintro x ⟨hx, _⟩ y ⟨hy, _⟩
        exact hcomm x hx y hy
    rw [← hB.2 C hC hBC]
    obtain ⟨b, hb⟩ := hB.1.1.1
    exact ⟨hd, b, hb, inf_le_right⟩
  by_cases hproper : ∀ b ∈ B, b ⊓ a ≠ ⊥
  · exact Or.inl (hgen a ha hproper)
  · push Not at hproper
    obtain ⟨b, hb, hzero⟩ := hproper
    have hbpa : b ≤ perp a := by
      have hb' := hcomm b (hBS hb) a ha
      unfold LatticeCommutes at hb'
      rw [hzero, bot_sup_eq] at hb'
      exact hb'.le.trans inf_le_right
    refine Or.inr (hgen (perp a) (hS.1.2.2.1 a ha) ?_)
    intro c hc hzero'
    obtain ⟨e, he, heb, hec⟩ := hB.1.1.2.2 b hb c hc
    have heBot : e ≤ (⊥ : L) := hzero' ▸ le_inf hec (heb.trans hbpa)
    exact hB.1.1.2.1 ((bot_unique heBot) ▸ he)

end BooleanQuasipointProof

open BooleanQuasipointProof

theorem solution {L : Type u} [CompleteLattice L] (perp : L → L) (horth : IsOrthomodular perp)
    (B : Set L) (hB : IsBooleanQuasipoint perp B) :
    ∃! S : Set L, IsBooleanSector perp S ∧ B ⊆ S := by
  obtain ⟨S, hS, hBS⟩ := existsSector horth hB.1.2
  refine ⟨S, ⟨hS, hBS⟩, ?_⟩
  rintro T ⟨hT, hBT⟩
  have hTS : T ⊆ S := by
    intro a ha
    rcases decidesInSector horth hB hT hBT ha with haB | hpaB
    · exact hBS haB
    · simpa only [horth.1.2.2 a] using hS.1.2.2.1 (perp a) (hBS hpaB)
  exact (hT.2.2 S hS.1 hS.2.1 hTS).symm
