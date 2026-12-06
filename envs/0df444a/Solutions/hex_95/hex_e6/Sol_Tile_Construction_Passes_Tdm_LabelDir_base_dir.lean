-- Prove2me | solution 1 for Tile.Construction.Passes.Tdm.LabelDir.base_dir
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:22:02.488994+00:00
-- url     : https://prove2.me/submissions/756e3118-7c9e-4035-a623-a879c8c0307e

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Lift.SpellFaithful
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.SpellFaithful

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

theorem digits_isDigit (i : ℕ) : ∀ a ∈ Nat.toDigits 10 i, a.isDigit = true :=
  fun _ h => Nat.isDigit_of_mem_toDigits (by norm_num) (by norm_num) h

/-- Digit prefixes followed by non-digit delimiters split uniquely. -/
theorem split_delim : ∀ {x y r r' : List Char} {c c' : Char},
    (∀ a ∈ x, a.isDigit = true) → (∀ a ∈ y, a.isDigit = true) →
    c.isDigit = false → c'.isDigit = false →
    (x ++ c :: r = y ++ c' :: r' ↔ x = y ∧ c = c' ∧ r = r')
  | [], [], _, _, _, _, _, _, _, _ => by simp
  | [], b :: y, _, _, c, _, _, hy, hc, _ => by
      have hb := hy b (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [h.1] at hc
        simp [hc] at hb
      · rintro ⟨h, -⟩; cases h
  | a :: x, [], _, _, _, c', hx, _, _, hc' => by
      have ha := hx a (by simp)
      constructor
      · intro h
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        rw [← h.1] at hc'
        simp [hc'] at ha
      · rintro ⟨h, -⟩; cases h
  | a :: x, b :: y, r, r', c, c', hx, hy, hc, hc' => by
      simp only [List.cons_append, List.cons.injEq]
      rw [split_delim (fun z hz => hx z (by simp [hz])) (fun z hz => hy z (by simp [hz])) hc hc']
      constructor
      · rintro ⟨rfl, h⟩; exact ⟨⟨rfl, h.1⟩, h.2⟩
      · rintro ⟨⟨rfl, h1⟩, h2⟩; exact ⟨rfl, h1, h2⟩

theorem toDigits_inj {i j : ℕ} (h : Nat.toDigits 10 i = Nat.toDigits 10 j) : i = j := by
  have h' : toString i = toString j := String.toList_inj.mp (by simpa using h)
  simpa using h'

@[simp] theorem toDigits_eq_iff (i j : ℕ) : Nat.toDigits 10 i = Nat.toDigits 10 j ↔ i = j :=
  ⟨toDigits_inj, fun h => h ▸ rfl⟩

/-- **Numerals followed by delimiters** (`simp` form). -/
@[simp] theorem toDigits_append_cons (i j : ℕ) (c c' : Char) (r r' : List Char)
    (hc : c.isDigit = false) (hc' : c'.isDigit = false) :
    Nat.toDigits 10 i ++ c :: r = Nat.toDigits 10 j ++ c' :: r' ↔ i = j ∧ c = c' ∧ r = r' := by
  rw [split_delim (digits_isDigit i) (digits_isDigit j) hc hc']
  constructor
  · rintro ⟨h, h2, h3⟩; exact ⟨toDigits_inj h, h2, h3⟩
  · rintro ⟨rfl, h2, h3⟩; exact ⟨rfl, h2, h3⟩

/-- **The last comma before a trailing numeral and `]` splits uniquely.** -/
theorem rsplit_comma {x y : List Char} (i j : ℕ)
    (h : x ++ ',' :: (Nat.toDigits 10 i ++ [']']) = y ++ ',' :: (Nat.toDigits 10 j ++ [']'])) :
    x = y ∧ i = j := by
  have hr := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.append_assoc, List.singleton_append, List.cons_append] at hr
  simp only [List.cons.injEq, true_and] at hr
  have hd : ∀ i : ℕ, ∀ a ∈ (Nat.toDigits 10 i).reverse, a.isDigit = true :=
    fun i a ha => digits_isDigit i a (List.mem_reverse.mp ha)
  have := (split_delim (r := x.reverse) (r' := y.reverse) (c := ',') (c' := ',') (hd i) (hd j)
      (by decide) (by decide)).mp
    (by simpa [List.append_assoc] using hr)
  refine ⟨List.reverse_injective this.2.2, toDigits_inj (List.reverse_injective this.1)⟩

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR spellR spellWR baseR spellGR GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (Parity relabel)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

theorem intercalate1 (s a : String) : String.intercalate s [a] = a := rfl

theorem intercalate2 (s a b : String) : String.intercalate s [a, b] = a ++ s ++ b := rfl

theorem intercalate3 (s a b c : String) :
    String.intercalate s [a, b, c] = a ++ s ++ b ++ s ++ c := rfl

theorem intercalate4 (s a b c d : String) :
    String.intercalate s [a, b, c, d] = a ++ s ++ b ++ s ++ c ++ s ++ d := rfl

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Passes.Delay.SpellFaithful2
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.SpellFaithful2

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

section Tdn

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (spellT GR routeSys allE tagR stockR mem_stockR)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

/-- **The TDN key names are injective.** -/
@[simp] theorem keyName_toList_inj (j j' : Pass) :
    (keyName j).toList = (keyName j').toList ↔ j = j' := by
  constructor
  · intro h
    unfold keyName at h
    split_ifs at h with h1 h2 h2
    · simp at h
      exact Fin.ext (by omega)
    · simp at h
    · simp at h
    · exact Fin.ext (by omega)
  · rintro rfl; rfl

/-- **Separation by literal heads.**  If a list of literal tags is pairwise prefix-incomparable,
two tagged lists that agree are headed by the same tag. -/
theorem sep_of_pairwise {tags : List (List Char)}
    (hpw : tags.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a)
    {i j : ℕ} (hi : i < tags.length) (hj : j < tags.length) {r r' : List Char}
    (h : tags[i] ++ r = tags[j] ++ r') : i = j := by
  by_cases hne : i = j
  · exact hne
  exfalso
  have h1 : tags[i] <+: tags[j] ++ r' := h ▸ List.prefix_append _ _
  have h2 : tags[j] <+: tags[j] ++ r' := List.prefix_append _ _
  rcases List.prefix_or_prefix_of_prefix h1 h2 with h3 | h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).1 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).2 h3
  · rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).2 h3
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hlt).1 h3

/-- The parity letter separates (no case split on the parities in the spelling lemmas). -/
theorem parityName_toList_append_inj (p p' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.parityName p).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.parityName p').toList ++ r' ↔ p = p' ∧ r = r' := by
  cases p <;> cases p' <;> dsimp only [Tile.Construction.Passes.Tdn.Core.parityName] <;> simp

end Tdn

section Travel

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Travel

section Bterm

open Tile.Construction.Family.SelectKeyedRoute (Port spell launchSpell stem parityName keyName phaseName)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

end Bterm

section CdRet

open Tile.Construction.Native.QT (rhoPow)

open Tile.Construction.Family.FrameAction (dirPerm)

end CdRet

section LiftStation

open Tile.Construction.Passes.Lift.Lift1J (GLab LL spellG spellC spellW baseL tag tag' ents stockG ctxTiles t0Tile globSys isCur)

open Tile.Construction.Passes.Lift.Lft1Control (State step written stateName finalKey renderStateName StateName renderFinalKey)

end LiftStation

section TrvStation

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag tag' entsT stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur)

open Tile.Construction.Travel.TrvControl (State step written stateName finalKey renderStateName StateName renderFinalKey FinalKey)

end TrvStation

end Tile.Construction.Passes.Delay.SpellFaithful2



end

-- source: Tile.Construction.Probe.SpellFaithful3
section

set_option autoImplicit false

namespace Tile.Construction.Probe.SpellFaithful3

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Native.RotatedRef

open Tile.Construction.Passes.Lift.SpellFaithful

open Tile.Construction.Passes.Delay.SpellFaithful2

theorem intercalate5 (s a b c d e : String) :
    String.intercalate s [a, b, c, d, e] = a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e := rfl

theorem intercalate6 (s a b c d e f : String) :
    String.intercalate s [a, b, c, d, e, f] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f := rfl

theorem intercalate7 (s a b c d e f g : String) :
    String.intercalate s [a, b, c, d, e, f, g] =
      a ++ s ++ b ++ s ++ c ++ s ++ d ++ s ++ e ++ s ++ f ++ s ++ g := rfl

section TdnStation

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN spellBase tag entsN stockG t0Tile globSys)

open Tile.Construction.Passes.Lift.Lift1J (LL isCur relabel)

open Tile.Construction.Passes.Tdn.Core (Pass keyName)

open Tile.Checker.TreeStock (ym zp)

@[simp] theorem tdn_bit_toList_inj (b b' : Bool) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ↔ b = b' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

@[simp] theorem tdn_bit_split (b b' : Bool) (r r' : List Char) :
    (Tile.Construction.Passes.Tdn.Core.bitName b).toList ++ r =
      (Tile.Construction.Passes.Tdn.Core.bitName b').toList ++ r' ↔ b = b' ∧ r = r' := by
  cases b <;> cases b' <;> simp [Tile.Construction.Passes.Tdn.Core.bitName]

/-- The twenty-one heads are pairwise incomparable (210 literal prefix checks). -/
theorem tagsN_pairwise : tagsN.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeL_lt (l : LL) : codeL l < tagsN.length := by
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
    (dsimp only [codeL, tagsN]; decide)

theorem codeG_lt (a : GLab) : codeG a < tagsN.length := by
  cases a <;> exact codeL_lt _

/-- **Every local spelling starts with the head of its constructor** (any label, any context;
the shear and `missing` spellings included). -/
theorem spellN_head (j : Pass) (p b : Bool) (l : LL) :
    ∃ r, (spellN j p b l).toList = tagsN[codeL l]'(codeL_lt l) ++ r := by
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  (dsimp only [spellN, spellBase, tagsN, codeL,
     Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
     Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
     Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
     Tile.Construction.Passes.Tdn.Core.shearSpelling,
     Tile.Construction.Passes.Tdn.Station.localLab,
         Tile.Construction.Passes.Tdn.Station.transitionLab,
     Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
     Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab]
   simp) <;> exact ⟨_, rfl⟩

/-- **Every station spelling starts with the head of its constructor.** -/
theorem spellG_head (a : GLab) : ∃ r, (spellG a).toList = tagsN[codeG a]'(codeG_lt a) ++ r := by
  cases a <;> exact spellN_head _ _ _ _

/-- **Equal station spellings come from the same constructor.** -/
theorem codeG_eq {a a' : GLab} (h : (spellG a).toList = (spellG a').toList) :
    codeG a = codeG a' := by
  obtain ⟨r, hr⟩ := spellG_head a
  obtain ⟨r', hr'⟩ := spellG_head a'
  exact sep_of_pairwise tagsN_pairwise (codeG_lt a) (codeG_lt a') (hr ▸ hr' ▸ h)

/-- The store edge separates. -/
theorem storeEdge_toList_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ↔ e = e' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

theorem storeEdge_toList_append_inj (e e' : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge)
    (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e').toList ++ r' ↔ e = e' ∧ r =
          r' := by
  cases e <;> cases e' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell] <;> simp

/-- The bridge direction separates. -/
theorem inout_toList_inj (o o' : Bool) :
    (if o then "out" else "in").toList = (if o' then "out" else "in").toList ↔ o = o' := by
  cases o <;> cases o' <;> simp

theorem inout_toList_append_inj (o o' : Bool) (r r' : List Char) :
    (if o then "out" else "in").toList ++ r = (if o' then "out" else "in").toList ++ r' ↔
      o = o' ∧ r = r' := by
  cases o <;> cases o' <;> simp

/-- A canonical non-shear label has the shape of its code. -/
theorem shp_of_code (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : Shp (codeG a) a := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL]
     first
     | exact ⟨_, _, rfl⟩
     | exact ⟨_, _, _, rfl⟩
     | exact ⟨_, _, _, _, rfl⟩
     | exact ⟨_, _, _, _, _, rfl⟩)

set_option linter.unusedSimpArgs false in
/-- **Injectivity of the base TDN station spelling** on canonical non-shear labels. -/
theorem spellN_inj_base (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (hs : NSN a = true) (hs' : NSN a' = true)
    (h : (spellG a).toList = (spellG a').toList) : a = a' := by
  have hsh := shp_of_code a' ha' hs'
  rw [← codeG_eq h] at hsh
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with ⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) |
    _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [Shp, codeG, codeL] at hsh
     first
     | obtain ⟨_, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, rfl⟩ := hsh
     | obtain ⟨_, _, _, _, _, rfl⟩ := hsh
     dsimp only [spellG, spellN, spellBase,
       Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
       Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
       Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
       Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
       Tile.Construction.Passes.Tdn.Station.localLab,
       Tile.Construction.Passes.Tdn.Station.transitionLab,
       Tile.Construction.Passes.Tdn.Station.transitionFields,
       Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
       Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
       List.cons_append, List.nil_append,
       intercalate1, intercalate2, intercalate3, intercalate4, intercalate5, intercalate6,
       intercalate7] at h
     simp (disch := decide) [parityName_toList_append_inj, storeEdge_toList_inj,
       storeEdge_toList_append_inj, inout_toList_inj, inout_toList_append_inj] at h ⊢
     simp_all [Fin.ext_iff])

theorem shearN_form {a : GLab} (hs : NSN a = false) :
    ∃ j p b l k, a = .prv j p b (.shear l k) := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · exact absurd hs (by simp [NSN])
  · rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _
    all_goals first
      | exact ⟨j, p, b, l, k, rfl⟩
      | exact absurd hs (Bool.eq_true_iff_ne_false.mp rfl)
      | (simp [NSN] at hs)

theorem shearN_toList (j : Pass) (p b : Bool) (l : LL) (k : ℕ) :
    (spellG (.prv j p b (.shear l k))).toList =
      "c43-r1-shear[tdn,".toList ++ ((spellG (.prv j p b l)).toList ++
        ',' :: (Nat.toDigits 10 k ++ [']'])) := by
  dsimp only [spellG, spellN, Tile.Construction.Passes.Tdn.Core.shearSpelling]
  simp

/-- The shear code is the code of a shear label only (a reader shear is not canonical, a
private shear is excluded by `NSN`). -/
theorem code_ne_shear (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) : codeG a ≠ 19 := by
  rcases a with ⟨j, p, l⟩ | ⟨j, p, b, l⟩ <;>
  rcases l with
      _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | (_ | _ | _) | _ | _ | _ <;>
  first
  | exact absurd ha (Bool.eq_false_iff.mp rfl)
  | exact absurd hs (Bool.eq_false_iff.mp rfl)
  | (dsimp only [codeG, codeL]; omega)

theorem shearN_ne (a : GLab) (ha : CanonN a = true) (hs : NSN a = true) (rest : List Char) :
    (spellG a).toList ≠ "c43-r1-shear[tdn,".toList ++ rest := by
  intro h
  obtain ⟨r, hr⟩ := spellG_head a
  have h19 : tagsN[19]'(by decide) = "c43-r1-shear[tdn,".toList := by
    dsimp only [tagsN]; simp
  have h2 : tagsN[codeG a]'(codeG_lt a) ++ r = tagsN[19]'(by decide) ++ rest := by
    rw [h19, ← hr, h]
  exact code_ne_shear a ha hs (sep_of_pairwise tagsN_pairwise (codeG_lt a) (by decide) h2)

/-- **The TDN station spelling is injective on the canonical labels** (outright). -/
theorem spellN_inj (a a' : GLab) (ha : CanonN a = true) (ha' : CanonN a' = true)
    (h : spellG a = spellG a') : a = a' := by
  have h' := congrArg String.toList h
  cases hs : NSN a <;> cases hs' : NSN a'
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    obtain ⟨j', p', b', l', k2, rfl⟩ := shearN_form hs'
    rw [shearN_toList, shearN_toList] at h'
    have h2 := (List.append_cancel_left_eq _ _ _).mp h'
    obtain ⟨hab, rfl⟩ := rsplit_comma k k2 h2
    have hc : ∀ (j : Pass) (p b : Bool) (l : LL) (k : ℕ),
        CanonN (.prv j p b (.shear l k)) = true →
        CanonN (.prv j p b l) = true ∧ NSN (.prv j p b l) = true := by
      intro j p b l k h
      rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, k⟩ | _ <;>
        simp_all [CanonN, NSN, privBase]
    have := spellN_inj_base _ _ (hc j p b l k ha).1 (hc j' p' b' l' k ha').1 (hc j p b l k ha).2
      (hc j' p' b' l' k ha').2 hab
    cases this
    rfl
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs
    rw [shearN_toList] at h'
    exact absurd h'.symm (shearN_ne a' ha' hs' _)
  · obtain ⟨j, p, b, l, k, rfl⟩ := shearN_form hs'
    rw [shearN_toList] at h'
    exact absurd h' (shearN_ne a ha hs _)
  · exact spellN_inj_base a a' ha ha' hs hs' h'

end TdnStation

section PatchTdn

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG stockG t0Tile globSys entsN tag)

open Tile.Construction.Passes.Tdn.RouteJ (spellT headE eT)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Checker.TreeStock (ym zp)

open Tile.Construction.Native.KeyParams (frameTile)

end PatchTdn

section PatchTrvRoute

open Tile.Construction.Travel.J (portSpell)

open Tile.Construction.Passes.Out.BtermLiftJ (luTile refSys tileOf_mem)

open Tile.Construction.Passes.Lift.Lift1J (relabel)

open Tile.Construction.Family.SelectKeyedRoute (Port zm)

end PatchTrvRoute

section Transfer

variable {La Lb : Type} [DecidableEq La] [DecidableEq Lb]

end Transfer

end Tile.Construction.Probe.SpellFaithful3



end

-- source: Tile.Construction.Passes.Tdm.SpellInj
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.SpellInj

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG)

open Tile.Construction.Passes.Tdm.StationRef (spellM spellBaseM)

open Tile.Construction.Family.FOrientCore (Functional)

theorem phi_digits (n : ℕ) : (Nat.toDigits 10 n).map phi = Nat.toDigits 10 n := by
  have h : ∀ c ∈ Nat.toDigits 10 n, phi c = c := by
    intro c hc
    have hd := Tile.Construction.Passes.Lift.SpellFaithful.digits_isDigit n c hc
    unfold phi
    split_ifs with hm
    · subst hm; exact absurd hd (by decide)
    · rfl
  exact (List.map_congr_left h).trans (List.map_id' _)

theorem phi_bit (v : Bool) :
    (if v = true then "1" else "0").toList.map phi = (if v = true then "1" else "0").toList := by
  cases v <;> decide

theorem phi_store (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList.map phi =
      (Tile.Construction.Passes.Lift.Lft1Spelling.storeEdgeSpell e).toList := by
  cases e <;> decide

theorem phi_inout (o : Bool) :
    (if o = true then "out" else "in").toList.map phi =
        (if o = true then "out" else "in").toList := by
  cases o <;> decide

theorem pass_lt (x : Pass) : x.val < 11 := by omega

theorem phi_lo (jm : Pass) (μ : Mode) (p b : Bool) (nxt : Bool) (n : ℕ) :
    (spellM jm μ p b (.lo nxt n)).toList.map phi =
      (spellN (castP jm) p b (.lo nxt n)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_ln (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.ln e)).toList.map phi =
      (spellN (castP jm) p b (.ln e)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_bi (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.bi)).toList.map phi =
      (spellN (castP jm) p b (.bi)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_cp (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.cp)).toList.map phi =
      (spellN (castP jm) p b (.cp)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_branch (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.branch v)).toList.map phi =
      (spellN (castP jm) p b (.branch v)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_q (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.q v)).toList.map phi =
      (spellN (castP jm) p b (.q v)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_d (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.d v)).toList.map phi =
      (spellN (castP jm) p b (.d v)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_sa (jm : Pass) (μ : Mode) (p b : Bool) (v : Bool) :
    (spellM jm μ p b (.sa v)).toList.map phi =
      (spellN (castP jm) p b (.sa v)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_store' (jm : Pass) (μ : Mode) (p b : Bool)
    (e : Tile.Construction.Passes.Lift.Lft1Spelling.StoreEdge) :
    (spellM jm μ p b (.store e)).toList.map phi =
      (spellN (castP jm) p b (.store e)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_northPath (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.northPath k)).toList.map phi =
      (spellN (castP jm) p b (.northPath k)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_evenJog (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.evenJog e)).toList.map phi =
      (spellN (castP jm) p b (.evenJog e)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_evenDrop (jm : Pass) (μ : Mode) (p b : Bool) (e : Fin 2) :
    (spellM jm μ p b (.evenDrop e)).toList.map phi =
      (spellN (castP jm) p b (.evenDrop e)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_oddRepair (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.oddRepair k)).toList.map phi =
      (spellN (castP jm) p b (.oddRepair k)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_returnPath (jm : Pass) (μ : Mode) (p b : Bool) (k : ℕ) :
    (spellM jm μ p b (.returnPath k)).toList.map phi =
      (spellN (castP jm) p b (.returnPath k)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_bridge (jm : Pass) (μ : Mode) (p b : Bool) (k : Fin 2) (o : Bool) :
    (spellM jm μ p b (.bridge k o)).toList.map phi =
      (spellN (castP jm) p b (.bridge k o)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_guideIn (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.guide .entrance)).toList.map phi =
      (spellN (castP jm) p b (.guide .entrance)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_guideEdge (jm : Pass) (μ : Mode) (p b : Bool) (i : Fin 62) :
    (spellM jm μ p b (.guide (.edge i))).toList.map phi =
      (spellN (castP jm) p b (.guide (.edge i))).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_guideFork (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.guide .fork)).toList.map phi =
      (spellN (castP jm) p b (.guide .fork)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_reset (jm : Pass) (μ : Mode) (p b : Bool)  :
    (spellM jm μ p b (.reset)).toList.map phi =
      (spellN (castP jm) p b (.reset)).toList ++ (modeStr μ).toList := by
  ((
      (
          dsimp only [spellM, spellBaseM, spellN, Tile.Construction.Passes.Tdn.StructJ.spellBase, modeStr,
            Tile.Construction.Passes.Tdm.North.lo, Tile.Construction.Passes.Tdm.North.localLab,
                Tile.Construction.Passes.Tdm.North.transitionLab,
            Tile.Construction.Passes.Tdm.North.transitionFields,
                Tile.Construction.Passes.Tdm.North.bridgeLab, Tile.Construction.Passes.Tdm.North.sa,
            Tile.Construction.Passes.Tdm.North.baseLab, Tile.Construction.Passes.Tdm.North.rawLab,
                Tile.Construction.Passes.Tdm.North.stateName,
            Tile.Construction.Passes.Tdm.North.bitName, Tile.Construction.Passes.Tdm.Core.modeSpell,
                Tile.Construction.Passes.Tdm.Core.passName,
            Tile.Construction.Passes.Tdm.Core.parityName,
                Tile.Construction.Passes.Tdm.Core.guidePortSpell,
            Tile.Construction.Passes.Tdm.ForkFamily.resetStartForkSpelling,
            Tile.Construction.Passes.Tdn.Core.lo, Tile.Construction.Passes.Tdn.Core.northBase,
            Tile.Construction.Passes.Tdn.Core.stateName, Tile.Construction.Passes.Tdn.Core.passName,
            Tile.Construction.Passes.Tdn.Core.parityName, Tile.Construction.Passes.Tdn.Core.bitName,
            Tile.Construction.Passes.Tdn.Core.guideIn, Tile.Construction.Passes.Tdn.Core.guideEdge,
            Tile.Construction.Passes.Tdn.Core.guideFork, Tile.Construction.Passes.Tdn.Core.resetStart,
            Tile.Construction.Passes.Tdn.Core.keyName,
            Tile.Construction.Passes.Tdn.Station.localLab,
            Tile.Construction.Passes.Tdn.Station.transitionLab,
            Tile.Construction.Passes.Tdn.Station.transitionFields,
            Tile.Construction.Passes.Tdn.Station.bridgeLab, Tile.Construction.Passes.Tdn.Station.sa,
            Tile.Construction.Passes.Tdn.Station.baseLab, Tile.Construction.Passes.Tdn.Station.rawLab,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate1,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate2,
                Tile.Construction.Passes.Lift.SpellFaithful.intercalate3,
            Tile.Construction.Passes.Lift.SpellFaithful.intercalate4,
                Tile.Construction.Probe.SpellFaithful3.intercalate5,
                Tile.Construction.Probe.SpellFaithful3.intercalate6,
            Tile.Construction.Probe.SpellFaithful3.intercalate7, castP]
          cases p <;> cases b <;> cases μ <;>
            simp [phi, phi_digits, phi_bit, phi_store, phi_inout, pass_lt])))

theorem phi_spellM (jm : Pass) (μ : Mode) (p b : Bool) (l : LL) (hl : NS l) :
    (spellM jm μ p b l).toList.map phi =
      (spellN (castP jm) p b l).toList ++ (modeStr μ).toList := by
  cases l with
  | shear l k => exact hl.elim
  | missing => exact hl.elim
  | lo nxt n => exact phi_lo jm μ p b nxt n
  | ln e => exact phi_ln jm μ p b e
  | bi => exact phi_bi jm μ p b
  | cp => exact phi_cp jm μ p b
  | branch v => exact phi_branch jm μ p b v
  | q v => exact phi_q jm μ p b v
  | d v => exact phi_d jm μ p b v
  | sa v => exact phi_sa jm μ p b v
  | store e => exact phi_store' jm μ p b e
  | northPath k => exact phi_northPath jm μ p b k
  | evenJog e => exact phi_evenJog jm μ p b e
  | evenDrop e => exact phi_evenDrop jm μ p b e
  | oddRepair k => exact phi_oddRepair jm μ p b k
  | returnPath k => exact phi_returnPath jm μ p b k
  | bridge k o => exact phi_bridge jm μ p b k o
  | guide g =>
    cases g with
    | entrance => exact phi_guideIn jm μ p b
    | edge i => exact phi_guideEdge jm μ p b i
    | fork => exact phi_guideFork jm μ p b
  | reset => exact phi_reset jm μ p b

end Tile.Construction.Passes.Tdm.SpellInj



end

-- source: Tile.Construction.Passes.Tdm.LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdm.Core (Pass Mode)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN)

open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM)

open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS phi_spellM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN spellG_head codeG_lt shearN_form)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional)

theorem canon_setP (j : Tile.Construction.Passes.Tdn.Core.Pass) (γ : GLab) :
    CanonN (setP j γ) = CanonN γ := by
  rcases γ with ⟨j', p, l⟩ | ⟨j', p, b, l⟩ <;> cases l <;> rfl

theorem ns_of_canon (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    ∃ j p b l, NS l ∧ (γ = .rdr j p l ∨ γ = .prv j p b l) := by
  rcases γ with ⟨j, p, l⟩ | ⟨j, p, b, l⟩
  · refine ⟨j, p, false, l, ?_, Or.inl rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl)
  · refine ⟨j, p, b, l, ?_, Or.inr rfl⟩
    cases l <;> first | trivial | exact absurd hγ (Bool.eq_false_iff.mp rfl) |
      exact absurd hs (Bool.eq_false_iff.mp rfl)

theorem phi_spellGM (jm : Pass) (μ : Mode) (γ : GLab) (hγ : CanonN γ = true) (hs : NSN γ = true) :
    (spellGM jm μ γ).toList.map phi =
      (spellG (setP (castP jm) γ)).toList ++ (modeStr μ).toList := by
  obtain ⟨j, p, b, l, hl, rfl | rfl⟩ := ns_of_canon γ hγ hs
  · exact phi_spellM jm μ p false l hl
  · exact phi_spellM jm μ p b l hl

theorem modeStr_len (μ : Mode) : (modeStr μ).toList.length = 2 := by
  cases μ <;> decide

theorem modeStr_inj {μ μ' : Mode} (h : (modeStr μ).toList = (modeStr μ').toList) : μ = μ' := by
  cases μ <;> cases μ' <;> first | rfl | exact absurd h (by decide)

/-- Non-shear against non-shear. -/
theorem base_dir_proof {jm jm' : Pass} {μ μ' : Mode} {γ γ' : GLab} (hγ : CanonN γ = true)
    (hγ' : CanonN γ' = true) (hs : NSN γ = true) (hs' : NSN γ' = true)
    (h : (spellGM jm μ γ).toList = (spellGM jm' μ' γ').toList) :
    setP (castP jm) γ = setP (castP jm') γ' ∧ μ = μ' := by
  have h1 := congrArg (List.map phi) h
  rw [phi_spellGM jm μ γ hγ hs, phi_spellGM jm' μ' γ' hγ' hs'] at h1
  obtain ⟨h2, h3⟩ := List.append_inj' h1 ((modeStr_len μ).trans (modeStr_len μ').symm)
  refine ⟨Tile.Construction.Probe.SpellFaithful3.spellN_inj _ _ ((canon_setP _ γ).trans hγ)
      ((canon_setP _ γ').trans hγ')
    (String.toList_inj.mp h2), modeStr_inj h3⟩

end Tile.Construction.Passes.Tdm.LabelDir



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Tdm in
open Tile.Construction.Passes.Tdm.LabelDir in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Tdm.Core (Pass Mode) in
open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab) in
open Tile.Construction.Passes.Tdn.StructJ (GLab spellG spellN dirG tag entsN) in
open Tile.Construction.Passes.Tdm.StationRef (spellM strTileM) in
open Tile.Construction.Passes.Tdm.SpellInj (phi castP modeStr NS) in
open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN tagsN) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional) in
theorem solution :
    ∀ {jm jm' : Pass} {μ μ' : Mode} {γ γ' : GLab} (hγ : CanonN γ = true)
    (hγ' : CanonN γ' = true) (hs : NSN γ = true) (hs' : NSN γ' = true)
    (h : (spellGM jm μ γ).toList = (spellGM jm' μ' γ').toList),
    setP (castP jm) γ = setP (castP jm') γ' ∧ μ = μ' :=
  @Tile.Construction.Passes.Tdm.LabelDir.base_dir_proof
end
