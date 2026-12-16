-- Prove2me | solution 1 for Lu2026OA.dm_of_construction
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:53:55.716323+00:00
-- url     : https://prove2.me/submissions/c6a41a60-be7d-4d9f-a017-f5470feb5484

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution
    (hC : ∀ s : ℕ, 5 ≤ s → Nat.Coprime s 6 → IsAdmissible (Lset s)) :
    ∀ s : ℕ, 5 ≤ s → Nat.Coprime s 6 → HasDMAdder (ZMod (3 * s)) := by
  have DA : ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G], Odd (Fintype.card G) →
      ∀ L : Finset (Quad G), IsAdmissible L → HasDMAdder G := by
    intro G _ _ _ hodd L hL
    have hdict : (IsDiffMatrix 4 (fun i (q : L) => colOf q.1 i) ∧
        IsAdder (fun i (q : L) => colOf q.1 i) (fun q => adderOf q.1)) ↔ IsAdmissible L := by
      have h2 : Function.Bijective (fun x : G => x + x) := by
        have hc : (Nat.card G).Coprime 2 := by
          rw [Nat.coprime_two_right, Nat.card_eq_fintype_card]; exact hodd
        have := Nat.Coprime.nsmul_right_bijective hc
        convert this using 1
        funext x; simp [two_nsmul]
      have hneg : Function.Bijective (fun x : G => -x) := (Equiv.neg G).bijective
      have hn2 : Function.Bijective (fun x : G => -(x + x)) := hneg.comp h2
      have hid : Function.Bijective (fun x : G => x) := Function.bijective_id
      have key : ∀ (f : G → G), Function.Bijective f → ∀ e : Fin 11,
          (Function.Bijective (fun q : L => f (form e q.1)) ↔ ∀ y, ∃! q, q ∈ L ∧ form e q = y) := by
        intro f hf e
        constructor
        · intro hb y
          obtain ⟨⟨q, hq⟩, hqy⟩ := hb.2 (f y)
          refine ⟨q, ⟨hq, hf.1 hqy⟩, ?_⟩
          rintro q' ⟨hq', hq'y⟩
          have : (⟨q', hq'⟩ : L) = ⟨q, hq⟩ := hb.1 (by simp only; rw [hq'y]; exact hqy.symm)
          exact congrArg Subtype.val this
        · intro h
          refine ⟨fun a b hab => ?_, fun y => ?_⟩
          · have := hf.1 hab
            obtain ⟨q, _, hu⟩ := h (form e a.1)
            have ha := hu a.1 ⟨a.2, rfl⟩
            have hb := hu b.1 ⟨b.2, this.symm⟩
            exact Subtype.ext (ha.trans hb.symm)
          · obtain ⟨x, rfl⟩ := hf.2 y
            obtain ⟨q, ⟨hq, hqx⟩, _⟩ := h x
            exact ⟨⟨q, hq⟩, by simp only [hqx]⟩
      constructor
      · rintro ⟨hD, hw, hA⟩ e
        fin_cases e
        · exact (key _ h2 0).1 (by convert hD 0 1 (by decide) using 1; funext q; (simp [colOf, form]) <;> abel)
        · exact (key _ h2 1).1 (by convert hD 3 2 (by decide) using 1; funext q; (simp [colOf, form]) <;> abel)
        · exact (key _ h2 2).1 (by convert hw using 1; funext q; (simp [adderOf, form]) <;> abel)
        · exact (key _ hid 3).1 (by convert hA 3 1 (by decide) using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel)
        · exact (key _ hid 4).1 (by convert hD 3 1 (by decide) using 1; funext q; (simp [colOf, form]) <;> abel)
        · exact (key _ hid 5).1 (by convert hA 2 1 (by decide) using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel)
        · exact (key _ hid 6).1 (by convert hD 2 1 (by decide) using 1; funext q; (simp [colOf, form]) <;> abel)
        · exact (key _ hid 7).1 (by convert hA 3 0 (by decide) using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel)
        · exact (key _ hid 8).1 (by convert hD 3 0 (by decide) using 1; funext q; (simp [colOf, form]) <;> abel)
        · exact (key _ hid 9).1 (by convert hA 2 0 (by decide) using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel)
        · exact (key _ hid 10).1 (by convert hD 2 0 (by decide) using 1; funext q; (simp [colOf, form]) <;> abel)
      · intro hAd
        have B : ∀ f : G → G, Function.Bijective f → ∀ e, Function.Bijective (fun q : L => f (form e q.1)) :=
          fun f hf e => (key f hf e).2 (hAd e)
        refine ⟨?_, ?_⟩
        · intro h l hhl
          fin_cases h <;> fin_cases l
          · exact absurd rfl hhl
          · convert B _ h2 0 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ hneg 10 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ hneg 8 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ hn2 0 using 1; funext q; (simp [colOf, form]) <;> abel
          · exact absurd rfl hhl
          · convert B _ hneg 6 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ hneg 4 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ hid 10 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ hid 6 using 1; funext q; (simp [colOf, form]) <;> abel
          · exact absurd rfl hhl
          · convert B _ hn2 1 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ hid 8 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ hid 4 using 1; funext q; (simp [colOf, form]) <;> abel
          · convert B _ h2 1 using 1; funext q; (simp [colOf, form]) <;> abel
          · exact absurd rfl hhl
        · refine ⟨?_, ?_⟩
          · convert B _ h2 2 using 1; funext q; (simp [adderOf, form]) <;> abel
          · intro h l hhl
            fin_cases h <;> fin_cases l
            · exact absurd rfl hhl
            · convert B _ h2 0 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ hneg 9 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ hneg 7 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ hn2 0 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · exact absurd rfl hhl
            · convert B _ hneg 5 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ hneg 3 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ hid 9 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ hid 5 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · exact absurd rfl hhl
            · convert B _ hn2 1 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ hid 7 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ hid 3 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · convert B _ h2 1 using 1; funext q; (simp [withAdder, adderOf, colOf, form]) <;> abel
            · exact absurd rfl hhl
    obtain ⟨hD, hw, hA⟩ := hdict.2 hL
    have hb : Function.Bijective (fun q : L => q.1.1) := by
      refine ⟨fun a b hab => ?_, fun y => ?_⟩
      · obtain ⟨q, _, hu⟩ := hL 0 a.1.1
        exact Subtype.ext ((hu a.1 ⟨a.2, rfl⟩).trans (hu b.1 ⟨b.2, hab.symm⟩).symm)
      · obtain ⟨q, ⟨hq, hqy⟩, _⟩ := hL 0 y
        exact ⟨⟨q, hq⟩, hqy⟩
    let e : G ≃ L := (Equiv.ofBijective _ hb).symm
    refine ⟨fun i g => colOf (e g).1 i, fun g => adderOf (e g).1, ?_, ?_⟩
    · intro h l hhl; exact (hD h l hhl).comp e.bijective
    · refine ⟨hw.comp e.bijective, ?_⟩
      intro h l hhl; exact (hA h l hhl).comp e.bijective
  intro s hs hcop
  haveI : NeZero (3 * s) := ⟨by omega⟩
  apply DA _ (Lset s) (hC s hs hcop)
  rw [ZMod.card]
  have : ¬ 2 ∣ s := fun h => absurd (Nat.Coprime.coprime_dvd_left h hcop) (by decide)
  rw [Nat.odd_iff]; omega


