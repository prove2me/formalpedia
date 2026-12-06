-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:51:56.826004+00:00
-- url     : https://prove2.me/submissions/7734176b-7fcb-4a2a-990b-96feef9a67e1

import Theorems.hex_6e.hex_71.Thm_Tile_Construction_Passes_Delay_SpellFaithful2_spellG_inj
import Definitions.hex_fa.hex_85.Def_Tile_Construction_Family_FStationCodebook
import Theorems.hex_a8.hex_54.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvLift_unpaint
import Theorems.hex_9c.hex_f1.Thm_Tile_Construction_Passes_Lift_LftCopyGrammar_recvCopy_unpaint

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

/-- If literal tags are pairwise prefix-incomparable, two tagged lists that agree carry the
same tag. -/
theorem sepR_of_pairwise {tags : List (List Char)}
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

theorem tagsR_pairwise : tagsR.Pairwise fun a b => ¬ a <+: b ∧ ¬ b <+: a := by
  decide

theorem codeR_lt {l : LR} (hl : Shallow l) : codeR l < tagsR.length := by
  cases l <;> first | exact absurd hl id | (dsimp only [codeR, tagsR]; decide)

/-- Every shallow spelling starts with the head of its constructor. -/
theorem spellR_tag (p : Parity) (k : RouteKey) (l : LR) (hl : Shallow l) :
    ∃ r, (spellR p k l).toList = tagsR[codeR l]'(codeR_lt hl) ++ r := by
  cases l <;> first
    | exact absurd hl id
    | (dsimp only [spellR, spellWR, baseR, tagsR, codeR,
        Tile.Construction.Passes.Lift.Lft1Route.resetStart,
        Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
        Tile.Construction.Passes.Lift.Lft1Route.tailFork,
        Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
        Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
        Tile.Construction.Passes.Lift.Lft1Route.westIn,
        Tile.Construction.Passes.Lift.Lft1Route.westEdge,
        Tile.Construction.Passes.Lift.Lft1Route.westArrive,
        Tile.Construction.Passes.Lift.Lft1Route.upperStart,
        Tile.Construction.Passes.Lift.Lft1Route.headEdge,
        Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,
        Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
        Tile.Construction.Passes.Lift.Lft1Route.keyed,
        Tile.Construction.Passes.Lift.Lft1Route.routeKeyName,
        Tile.Construction.Passes.Lift.Lft1Shear.shearLabel,
        intercalate1, intercalate2, intercalate3, intercalate4]
       (try split) <;> simp <;> exact ⟨_, rfl⟩)

/-- Equal shallow spellings come from the same constructor. -/
theorem codeR_eq {p p' : Parity} {k k' : RouteKey} {l l' : LR} (hl : Shallow l)
    (hl' : Shallow l') (h : (spellR p k l).toList = (spellR p' k' l').toList) :
    codeR l = codeR l' := by
  obtain ⟨r, hr⟩ := spellR_tag p k l hl
  obtain ⟨r', hr'⟩ := spellR_tag p' k' l' hl'
  exact sepR_of_pairwise tagsR_pairwise (codeR_lt hl) (codeR_lt hl') (hr ▸ hr' ▸ h)

theorem shallowR_of_notShear {l : LR} (hl : NotShear l) : Shallow l := by
  cases l <;> first | exact absurd hl id | trivial

/-- The parity letter separates. -/
theorem paritySpell_toList_append_inj (p p' : Parity) (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell p').toList ++ r' ↔ p = p' ∧ r =
          r' := by
  cases p <;> cases p' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell] <;> simp

/-- The key suffix separates. -/
theorem routeKeyName_toList_inj (k k' : RouteKey) :
    (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList =
      (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k').toList ↔ k = k' := by
  cases k <;> cases k' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Route.routeKeyName] <;> simp

theorem routeKeyName_toList_append_inj (k k' : RouteKey) (r r' : List Char) :
    (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k).toList ++ r =
      (Tile.Construction.Passes.Lift.Lft1Route.routeKeyName k').toList ++ r' ↔ k = k' ∧ r = r' := by
  cases k <;> cases k' <;> dsimp only
                              [Tile.Construction.Passes.Lift.Lft1Route.routeKeyName] <;> simp

/-- The lower-phase word separates. -/
theorem phaseWordR_toList_append_inj (f f' : Bool) (r r' : List Char) :
    (if f then "first" else "middle").toList ++ r =
      (if f' then "first" else "middle").toList ++ r' ↔ f = f' ∧ r = r' := by
  cases f <;> cases f' <;> simp

/-- **Injectivity of the base (non-shear) route spelling.** -/
theorem spellR_inj_base (p p' : Parity) (k k' : RouteKey) (l l' : LR) (hl : NotShear l)
    (hl' : NotShear l')
    (h : (spellR p k l).toList = (spellR p' k' l').toList) : p = p' ∧ k = k' ∧ l = l' := by
  have hc := codeR_eq (shallowR_of_notShear hl) (shallowR_of_notShear hl') h
  rcases l with _ | i | _ | f | ⟨f, i⟩ | _ | i | _ | _ | i | _ | ⟨l, kk⟩ | _ <;>
  rcases l' with _ | i' | _ | f' | ⟨f', i'⟩ | _ | i' | _ | _ | i' | _ | ⟨l', kk'⟩ | _
  case launch.launch =>
    cases p <;> cases p' <;> cases k <;> cases k' <;>
      ((dsimp only [spellR, spellWR, baseR, Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,
          Tile.Construction.Passes.Lift.Lft1Spelling.paritySpell,
          Tile.Construction.Passes.Delay.Control.Parity.flip] at h ⊢) <;>
        simp at h ⊢)
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeR] at hc; omega)
    | ((dsimp only [spellR, spellWR, baseR, Tile.Construction.Passes.Lift.Lft1Route.resetStart,
        Tile.Construction.Passes.Lift.Lft1Route.tailEdge,
        Tile.Construction.Passes.Lift.Lft1Route.tailFork,
        Tile.Construction.Passes.Lift.Lft1Route.lowerStart,
        Tile.Construction.Passes.Lift.Lft1Route.lowerEdge,
        Tile.Construction.Passes.Lift.Lft1Route.westIn,
        Tile.Construction.Passes.Lift.Lft1Route.westEdge,
        Tile.Construction.Passes.Lift.Lft1Route.westArrive,
        Tile.Construction.Passes.Lift.Lft1Route.upperStart,
        Tile.Construction.Passes.Lift.Lft1Route.headEdge,
        Tile.Construction.Passes.Lift.Lft1Route.nextLaunch,
        Tile.Construction.Passes.Lift.Lft1Route.routeLabel,
        Tile.Construction.Passes.Lift.Lft1Route.keyed,
         intercalate1, intercalate2, intercalate3, intercalate4] at h) <;>
       simp (disch := decide) [paritySpell_toList_append_inj, routeKeyName_toList_inj,
         routeKeyName_toList_append_inj, phaseWordR_toList_append_inj] at h ⊢ <;>
       first
         | exact h
         | (simp [h]; done)
         | tauto)

/-- **Injectivity of the route spelling on shallow labels.** -/
theorem spellR_inj (p p' : Parity) (k k' : RouteKey) (l l' : LR) (hl : Shallow l)
    (hl' : Shallow l') (h : spellR p k l = spellR p' k' l') : p = p' ∧ k = k' ∧ l = l' := by
  have h' := congrArg String.toList h
  have hc := codeR_eq hl hl' h'
  rcases l with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨a, i⟩ | _ <;>
  rcases l' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨b, j⟩ | _
  all_goals first
    | exact absurd hl id
    | exact absurd hl' id
    | (dsimp only [codeR] at hc; omega)
    | exact spellR_inj_base p p' k k' _ _ trivial trivial h'
    | (have hs : (spellR p k a).toList ++ ',' :: (Nat.toDigits 10 i ++ [']']) =
          (spellR p' k' b).toList ++ ',' :: (Nat.toDigits 10 j ++ [']']) := by
          dsimp only [spellR, spellWR, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel] at h' ⊢
          simpa using h'
       obtain ⟨hab, rfl⟩ := rsplit_comma i j hs
       obtain ⟨rfl, rfl, rfl⟩ := spellR_inj_base p p' k k' a b hl hl' hab
       exact ⟨rfl, rfl, rfl⟩)

end Tile.Construction.Passes.Lift.SpellFaithful



end

-- source: Tile.Construction.Family.FStationCodebook
section

set_option autoImplicit false

namespace Tile.Construction.Family.FStationCodebook

/-- **Soundness of the mask checker**: a passing list has no repeated code and avoids the
initial mask. -/
theorem maskCheck_sound : ∀ (l : List ℕ) (m : ℕ), maskCheck l m = true →
    l.Nodup ∧ ∀ c ∈ l, m.testBit c = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | c :: cs, m, h => by
    simp only [maskCheck, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hc, hrest⟩ := h
    obtain ⟨hnd, hav⟩ := maskCheck_sound cs _ hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => ?_, hnd⟩, fun c' hc' => ?_⟩
    · have := hav c hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · exact hc
      · have := hav c' hc'
        rw [Nat.testBit_or] at this
        simp only [Bool.or_eq_false_iff] at this
        exact this.1

theorem maskCheck_nodup {l : List ℕ} (h : maskCheck l 0 = true) : l.Nodup :=
  (maskCheck_sound l 0 h).1

/-- A function on a finite range is injective when the list of its codes has no repetition. -/
theorem injective_of_nodup {n : ℕ} {α : Type} (f : Fin n → α) (code : α → ℕ)
    (hcode : Function.Injective code)
    (h : ((List.finRange n).map (fun x => code (f x))).Nodup) : Function.Injective f := by
  intro x y hxy
  exact List.inj_on_of_nodup_map h (List.mem_finRange x) (List.mem_finRange y)
    (by simp only [hxy])

section Trv

open Tile.Construction.Travel.TrvControl (State StateName FinalKey stateName finalKey)

open Tile.Construction.Travel.TrvKey (Key Mode)

end Trv

section Lift

open Tile.Construction.Passes.Lift.Lft1Control (State StateName FinalKey stateName finalKey)

theorem liftCode_injective : Function.Injective liftCode := by
  intro a b h
  rcases a with n | _ | (_ | _ | _) <;> rcases b with n' | _ | (_ | _ | _) <;>
    simp only [liftCode] at h <;>
    first
    | rfl
    | (congr 1; omega)
    | omega

/-- The one kernel run of the LIFT_1 name checker. -/
theorem liftMask_true : liftMask = true := by decide +kernel

/-- **`LiftNameCodebook`**: the 161 LIFT_1 state names are distinct. -/
theorem liftName : Tile.Construction.Passes.Delay.SpellFaithful2.LiftNameCodebook :=
  injective_of_nodup stateName liftCode liftCode_injective (maskCheck_nodup liftMask_true)

/-- The one kernel run of the LIFT_1 final-key checker. -/
theorem liftFinal_true : liftFinalCheck = true := by decide +kernel

theorem lift_final_name (x : State) (k : FinalKey) (h : finalKey x = some k) :
    stateName x = .final k := by
  have := (List.all_eq_true.mp liftFinal_true) x (List.mem_finRange x)
  rw [h] at this
  exact beq_iff_eq.mp this

/-- **`LiftFinalCodebook`**: a LIFT_1 final key is carried by one state only. -/
theorem liftFinal : Tile.Construction.Passes.Delay.SpellFaithful2.LiftFinalCodebook := by
  intro x x' h hs
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hs
  apply liftName
  rw [lift_final_name x k hk, lift_final_name x' k (h ▸ hk)]

end Lift

end Tile.Construction.Family.FStationCodebook



end

-- source: Tile.Construction.Travel.TrvStationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvStationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State written step)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Travel.J (GLab spellG spellT baseT tag entsT dirG)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL relabel inLab isPriv dirF FaceF relabelMove)

theorem endsBr_append (a c : String) (hc : EndsBr c) : EndsBr (a ++ c) := by
  unfold EndsBr at hc ⊢
  rw [String.toList_append, List.getLast?_append, hc]
  rfl

theorem endsBr_brbr : EndsBr "]]" := by unfold EndsBr; decide

theorem endsBr_br : EndsBr "]" := by unfold EndsBr; decide

end Tile.Construction.Travel.TrvStationOrient



end

-- source: Tile.Construction.Passes.Lift.Lft1StationOrient
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1StationOrient

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW tag ents dirG Ent LL relabel inLab isPriv dirF FaceF relabelMove)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

theorem northPort_endsBr (x : NorthPort) : EndsBr (northPortSpell x) := by
  cases x
  all_goals
    unfold northPortSpell
    try unfold northBase
    apply endsBr_append
    exact endsBr_brbr

theorem guidePort_endsBr (p : Parity) (q : State) (g : GuidePort) :
    EndsBr (guidePortSpell p q g) := by
  cases g
  all_goals
    unfold guidePortSpell
    apply endsBr_append
    exact endsBr_br

theorem reset_endsBr (p : Parity) (q : State) : EndsBr (resetStartSpell p q) := by
  unfold resetStartSpell
  apply endsBr_append
  exact endsBr_br

end Tile.Construction.Passes.Lift.Lft1StationOrient



end

-- source: Tile.Construction.Travel.TrvLabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Travel.TrvLabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Travel.TrvControl (State StateName renderStateName stateName)

open Tile.Construction.Travel.TrvSpelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort paritySpell)

open Tile.Construction.Travel.TrvKey (Key keyName)

open Tile.Construction.Family.SelectKeyedRoute (Port)

open Tile.Construction.Travel.J (GLab spellG spellT baseT dirG portSpell spellRL portRL)

open Tile.Construction.Passes.Lift.Lift1J (LL dirF)

open Tile.Construction.Passes.Out.BtermLiftJ (inDir)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br endsBr_brbr)

theorem char7_eq {c c' : Char} {L : String} (h : Char7 c L) (h' : Char7 c' L) : c = c' := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := h'
  rw [hr] at hr'
  simp only [List.cons.injEq] at hr'
  exact hr'.2.2.2.2.2.2.2.1

theorem notBr_append (a c : String) (hc : NotBr c) (hne : c.toList ≠ []) : NotBr (a ++ c) := by
  unfold NotBr at hc ⊢
  rw [String.toList_append, List.getLast?_append]
  cases h : c.toList.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hne
  | some x => rw [h] at hc; simpa using hc

theorem not_endsBr_notBr {L : String} (h1 : EndsBr L) (h2 : NotBr L) : False := h2 h1

end Tile.Construction.Travel.TrvLabelDir



end

-- source: Tile.Construction.Passes.Lift.Lft1LabelDir
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lft1LabelDir

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control (State)

open Tile.Construction.Passes.Lift.Lft1Spelling (NorthPort northPortSpell northBase guidePortSpell resetStartSpell GuidePort transitionOf)

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey routeKeyName)

open Tile.Construction.Passes.Lift.Lift1J (GLab spellG spellC baseL spellW dirG LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR GR dirR spellR spellWR baseR)

open Tile.Construction.Travel.TrvStationOrient (EndsBr endsBr_append endsBr_br)

open Tile.Construction.Travel.TrvLabelDir (Char7 char7_eq NotBr notBr_append not_endsBr_notBr)

theorem north_c7 (g : NorthPort) : Char7 'n' (northPortSpell g) := by
  cases g <;> (dsimp only [Char7, northPortSpell, northBase]) <;> simp []

theorem guide_c7 (p : Parity) (q : State) (g : GuidePort) :
    Char7 'g' (guidePortSpell p q g) ∨ Char7 'e' (guidePortSpell p q g) := by
  cases g
  · left; dsimp only [Char7, guidePortSpell]; simp []
  · right; dsimp only [Char7, guidePortSpell]; simp []
  · left; dsimp only [Char7, guidePortSpell]; simp []

theorem reset_c7 (p : Parity) (q : State) : Char7 'r' (resetStartSpell p q) := by
  dsimp only [Char7, resetStartSpell]; simp []

theorem shear_c7 (x : String) (k : ℕ) :
    Char7 's' (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Shear.shearLabel]; simp []

theorem rst_c7 (p : Parity) (k : RouteKey) : Char7 'r'
    (Tile.Construction.Passes.Lift.Lft1Route.resetStart p k) := by
  dsimp only [Char7, Tile.Construction.Passes.Lift.Lft1Route.resetStart]; simp []

theorem north_endsBr (g : NorthPort) : EndsBr (northPortSpell g) :=
  Tile.Construction.Passes.Lift.Lft1StationOrient.northPort_endsBr g

theorem shear_endsBr (x : String) (k : ℕ) : EndsBr
    (Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k) := by
  unfold Tile.Construction.Passes.Lift.Lft1Shear.shearLabel
  apply endsBr_append
  exact endsBr_br

theorem keyName_notBr (k : RouteKey) : NotBr (routeKeyName k) ∧ (routeKeyName k).toList ≠ [] := by
  cases k <;> exact ⟨by unfold NotBr; decide, by decide⟩

theorem keyed_notBr (k : RouteKey) (base : String) :
    NotBr (Tile.Construction.Passes.Lift.Lft1Route.keyed k base) := by
  unfold Tile.Construction.Passes.Lift.Lft1Route.keyed
  exact notBr_append _ _ (keyName_notBr k).1 (keyName_notBr k).2

theorem launch_notBr (p : Parity) (k : RouteKey) :
    NotBr (Tile.Construction.Passes.Lift.Lft1Route.nextLaunch p k) := by
  cases k
  · unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
    exact notBr_append _ _ (by unfold NotBr; decide) (by decide)
  · unfold Tile.Construction.Passes.Lift.Lft1Route.nextLaunch
    exact notBr_append _ _ (by unfold NotBr; decide) (by decide)

/-- The four spelling classes of a canonical LIFT_1 station label. -/
theorem station_class (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) :
    (∃ g, spellG γ = northPortSpell g) ∨
    (∃ p x g, spellG γ = guidePortSpell p x g) ∨
    (dirG γ = ym ∧ ∃ p x, spellG γ = resetStartSpell p x) ∨
    (∃ g k, spellG γ = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel (northPortSpell g)
        k) := by
  rcases γ with ⟨p, x, l⟩ | ⟨p, s, b, l⟩
  · cases l with
    | lo nxt n => exact Or.inl ⟨.lo p x n, rfl⟩
    | ln e => exact Or.inl ⟨.ln p x e, rfl⟩
    | bi => exact Or.inl ⟨.bi p x, rfl⟩
    | cp => exact Or.inl ⟨.cp p x, rfl⟩
    | branch b' => exact Or.inl ⟨.branch p x b', rfl⟩
    | q b' => exact Or.inl ⟨.q p x b', rfl⟩
    | d b' => exact Or.inl ⟨.d p x b', rfl⟩
    | sa b' => exact Or.inl ⟨.sa p x b', rfl⟩
    | guide g => exact Or.inr (Or.inl ⟨p, x, g, rfl⟩)
    | reset => exact Or.inr (Or.inr (Or.inl ⟨rfl, p, x, rfl⟩))
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Lift.Lift1J.isCur])
  · cases l with
    | store e => exact Or.inl ⟨.store (transitionOf p s b) e, rfl⟩
    | northPath n => exact Or.inl ⟨.northPath (transitionOf p s b) n, rfl⟩
    | evenJog e => exact Or.inl ⟨.evenJog (transitionOf p s b) e, rfl⟩
    | evenDrop e => exact Or.inl ⟨.evenDrop (transitionOf p s b) e, rfl⟩
    | oddRepair n => exact Or.inl ⟨.oddRepair (transitionOf p s b) n, rfl⟩
    | returnPath n => exact Or.inl ⟨.returnPath (transitionOf p s b) n, rfl⟩
    | bridge k o => exact Or.inl ⟨.bridge (transitionOf p s b) k o, rfl⟩
    | shear l k =>
      refine Or.inr (Or.inr (Or.inr ?_))
      cases l with
      | store e => exact ⟨.store (transitionOf p s b) e, k, rfl⟩
      | northPath n => exact ⟨.northPath (transitionOf p s b) n, k, rfl⟩
      | evenJog e => exact ⟨.evenJog (transitionOf p s b) e, k, rfl⟩
      | evenDrop e => exact ⟨.evenDrop (transitionOf p s b) e, k, rfl⟩
      | oddRepair n => exact ⟨.oddRepair (transitionOf p s b) n, k, rfl⟩
      | returnPath n => exact ⟨.returnPath (transitionOf p s b) n, k, rfl⟩
      | bridge k' o => exact ⟨.bridge (transitionOf p s b) k' o, k, rfl⟩
      | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
          Tile.Construction.Passes.Delay.SpellFaithful2.privBase])
    | _ => exact absurd hγ (by simp [Tile.Construction.Passes.Delay.SpellFaithful2.CanonB,
        Tile.Construction.Passes.Delay.SpellFaithful2.privBase])

theorem dirR_rst (p : Parity) (k : RouteKey) : dirR (p, k, .resetStart) = ym := by
  show ((Tile.Construction.Passes.Lift.Lift1RouteJ.searchR .resetStart).map
      Tile.Construction.Passes.Lift.Lift1RouteJ.EntR.ind).getD xp = ym
  decide

/-- A base (non-shear) route label: keyed, the launch, or the reset start. -/
theorem base_class (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.NotShear l) :
    NotBr (spellR p k l) ∨ (spellR p k l = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k ∧
        l = .resetStart) := by
  cases l with
  | resetStart => exact Or.inr ⟨rfl, rfl⟩
  | launch => exact Or.inl (launch_notBr p k)
  | shear l k => exact (hl : False).elim
  | missing => exact (hl : False).elim
  | _ => exact Or.inl (keyed_notBr k _)

/-- The classes of a shallow LIFT_1 route label. -/
theorem route_class (p : Parity) (k : RouteKey) (l : LR)
    (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l) :
    NotBr (spellR p k l) ∨ (spellR p k l = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k ∧
        l = .resetStart) ∨
    (∃ x n, spellR p k l = Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x n ∧
      (NotBr x ∨ x = Tile.Construction.Passes.Lift.Lft1Route.resetStart p k)) := by
  cases l with
  | shear l' n =>
    refine Or.inr (Or.inr ⟨spellR p k l', n, rfl, ?_⟩)
    rcases base_class p k l' hl with h | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  | missing => exact (hl : False).elim
  | resetStart => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | launch => exact Or.inl (launch_notBr p k)
  | _ => exact Or.inl (keyed_notBr k _)

/-- Equal shear labels have equal crossed labels. -/
theorem shear_split {x y : String} {k k' : ℕ}
    (h : Tile.Construction.Passes.Lift.Lft1Shear.shearLabel x k =
        Tile.Construction.Passes.Lift.Lft1Shear.shearLabel y k') : x = y := by
  have h' := congrArg String.toList h
  have h2 : ("c43-r1-shear[lft,".toList ++ x.toList) ++ ',' :: (Nat.toDigits 10 k ++ [']']) =
      ("c43-r1-shear[lft,".toList ++ y.toList) ++ ',' :: (Nat.toDigits 10 k' ++ [']']) := by
    dsimp only [Tile.Construction.Passes.Lift.Lft1Shear.shearLabel] at h'
    simpa [] using h'
  have h3 := (Tile.Construction.Passes.Lift.SpellFaithful.rsplit_comma k k' h2).1
  exact String.toList_inj.mp (List.append_cancel_left h3)

theorem station_endsBr (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) : EndsBr (spellG γ) := by
  rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p, x, g, hg⟩ | ⟨-, p, x, hg⟩ | ⟨g, k, hg⟩ <;> rw [hg]
  · exact north_endsBr g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.guidePort_endsBr p x g
  · exact Tile.Construction.Passes.Lift.Lft1StationOrient.reset_endsBr p x
  · exact shear_endsBr _ k

/-- A station label against a route label. -/
theorem station_route (γ : GLab) (hγ : Tile.Construction.Passes.Delay.SpellFaithful2.CanonB γ =
    true) (p : Parity)
    (k : RouteKey) (l : LR) (hl : Tile.Construction.Passes.Lift.SpellFaithful.Shallow l)
        (h : spellG γ = spellR p k l) :
    dirG γ = dirR (p, k, l) := by
  have hs := station_endsBr γ hγ
  rcases route_class p k l hl with hn | ⟨hr, rfl⟩ | ⟨x, n, hx, hxc⟩
  · exact (not_endsBr_notBr hs (h ▸ hn)).elim
  · -- the reset start
    have H := rst_c7 p k
    rw [← hr, ← h] at H
    rw [dirR_rst]
    rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p', x, g, hg⟩ | ⟨hd, -⟩ | ⟨g, k', hg⟩
    · rw [hg] at H; exact absurd (char7_eq (north_c7 g) H) (by decide)
    · rw [hg] at H
      rcases guide_c7 p' x g with H' | H' <;> exact absurd (char7_eq H' H) (by decide)
    · exact hd
    · rw [hg] at H; exact absurd (char7_eq (shear_c7 _ k') H) (by decide)
  · -- a route shear label
    have H := shear_c7 x n
    rw [← hx, ← h] at H
    rcases station_class γ hγ with ⟨g, hg⟩ | ⟨p', y, g, hg⟩ | ⟨-, p', y, hg⟩ | ⟨g, k', hg⟩
    · rw [hg] at H; exact absurd (char7_eq (north_c7 g) H) (by decide)
    · rw [hg] at H
      rcases guide_c7 p' y g with H' | H' <;> exact absurd (char7_eq H' H) (by decide)
    · rw [hg] at H; exact absurd (char7_eq (reset_c7 p' y) H) (by decide)
    · have hxy := shear_split (hg.symm.trans (h.trans hx))
      rcases hxc with hxn | rfl
      · exact (not_endsBr_notBr (hxy ▸ north_endsBr g) hxn).elim
      · exact absurd (char7_eq (north_c7 g) (hxy ▸ rst_c7 p k)) (by decide)

/-- **The receiving direction of a LIFT_1 label is a function of its spelling.** -/
theorem recvL_functional {L : String} {d d' : Direction 3} (h : RecvL L d) (h' : RecvL L d') :
    d = d' := by
  rcases h with ⟨γ, hγ, rfl, rfl⟩ | ⟨p, k, l, hl, rfl, rfl⟩ <;>
  rcases h' with ⟨γ', hγ', he, rfl⟩ | ⟨p', k', l', hl', he, rfl⟩
  · rw [Tile.Construction.Passes.Delay.SpellFaithful2.spellG_inj
      Tile.Construction.Family.FStationCodebook.liftName
      Tile.Construction.Family.FStationCodebook.liftFinal _ _ hγ hγ' he.symm]
  · exact station_route γ hγ p' k' l' hl' he.symm
  · exact (station_route γ' hγ' p k l hl he).symm
  · obtain ⟨rfl, rfl, rfl⟩ := Tile.Construction.Passes.Lift.SpellFaithful.spellR_inj p p' k k' l l'
      hl hl' he.symm
    rfl

end Tile.Construction.Passes.Lift.Lft1LabelDir



end

-- source: Tile.Construction.Passes.Lift.LftCopyGrammar
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell)

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (LL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn)

open Tile.Construction.Labels.ReplaceChunks (concat render Chunk)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

end Tile.Construction.Passes.Lift.LftCopyGrammar.SourceWord

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR)

open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr)

end Tile.Construction.Passes.Lift.LftCopyGrammar.RouteDomain

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

end Tile.Construction.Passes.Lift.LftCopyGrammar

namespace Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

open Tile.Construction.Passes.Lift.Lft1Control (State written step)

open Tile.Construction.Passes.Lift.Lft1Spelling

attribute [local irreducible] Old

end Tile.Construction.Passes.Lift.LftCopyGrammar.OldSource

namespace Tile.Construction.Passes.Lift.LftCopyGrammar

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.CopyFamily (identityState)

open Tile.Construction.Passes.Lift.Lift1J

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR)

open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe)

open Tile.Construction.Travel.TrvComponentOrient (FrameSafe)

theorem recvLft_functional_proof : Functional RecvLft := by
  intro L d d' h h'
  apply Tile.Construction.Passes.Lift.Lft1LabelDir.recvL_functional
  · exact h.elim recvLift_unpaint recvCopy_unpaint
  · exact h'.elim recvLift_unpaint recvCopy_unpaint

end Tile.Construction.Passes.Lift.LftCopyGrammar



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.LftCopyGrammar in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Spelling (StoreEdge GuidePort paritySpell bitSpell storeEdgeSpell) in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J (LL) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.Construction.Select.StoreSpelling (NoByte NoStartIn) in
open Tile.Construction.Labels.ReplaceChunks (concat render Chunk) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lft1Spelling (paritySpell) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR MoveR setFaceR shiftedR crossedGlueR bridgeTileR bridgeMovesR beforeBridgeR afterBridgeR shearGoR shearMovesR headPieceR WR HR TR LoR allE luE luTileR) in
open Tile.Construction.Passes.Lift.PaintLiftRaw (cleanL cleanTile noLaunch launchZp TBr LoBr) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J (Ent GLab LL ents relabel tag spellG2 dirG inLab spellW) in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe) in
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe) in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe) in
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe) in
open Tile.Construction.Passes.Lift.Lft1Control (State written step) in
open Tile.Construction.Passes.Lift.Lft1Spelling in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.CopyFamily (identityState) in
open Tile.Construction.Passes.Lift.Lift1J in
open Tile.Construction.Passes.Lift.Lift1RouteJ (LR EntR allE dirR spellWR) in
open Tile.Construction.Family.FOrientCore (OrientedBy Functional Safe) in
open Tile.Construction.Travel.TrvComponentOrient (FrameSafe) in
theorem solution :
    Functional RecvLft :=
  @Tile.Construction.Passes.Lift.LftCopyGrammar.recvLft_functional_proof
end
