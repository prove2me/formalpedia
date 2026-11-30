-- Prove2me | solution 1 for SteinitzExchange.Duality.Supplement.supConv_exc
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:23:18.804945+00:00
-- url     : https://prove2.me/submissions/91d7dff4-7f2a-4e18-b59e-9758dd8d8a42

import Mathlib
import Definitions.hex_07.hex_19.Def_SteinitzExchange_Duality_IntegralBaseSet
import Definitions.hex_66.hex_ca.Def_SteinitzExchange_Duality_Exchange
import Definitions.hex_d1.hex_2f.Def_SteinitzExchange_Duality_Supplement_Convolution

open SteinitzExchange
open SteinitzExchange.Duality
open SteinitzExchange.Duality.Supplement

/-- Murota 1996, p. 303, Theorem 6.10. Let `B₁, B₂ ⊆ ℤ^V` be finite integral base sets. If
`ω₁ : B₁ → ℝ` and `ω₂ : B₂ → ℝ` satisfy (EXC), then the supremum convolution
`ω₁ □ ω₂ : B₁ + B₂ → ℝ` satisfies (EXC). -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (B₁ B₂ : Finset (V → ℤ)) (hB₁ : IsIntegralBaseSet B₁) (hB₂ : IsIntegralBaseSet B₂)
    (ω₁ ω₂ : (V → ℤ) → ℝ) (hω₁ : SatisfiesEXC B₁ ω₁) (hω₂ : SatisfiesEXC B₂ ω₂) :
    SatisfiesEXC (minkSum B₁ B₂) (supConv B₁ ω₁ B₂ ω₂) := by
      classical
      obtain ⟨E, hE⟩ : ∃ E : Set ((V ⊕ V) → ℤ) → (((V ⊕ V) → ℤ) → ℝ) → Prop, ∀ S f, E S f ↔
          ∀ x ∈ S, ∀ y ∈ S, ∀ u : (V ⊕ V), y u < x u →
            ∃ v : (V ⊕ V), x v < y v ∧ x - chi u + chi v ∈ S ∧ y + chi u - chi v ∈ S ∧
              f x + f y ≤ f (x - chi u + chi v) + f (y + chi u - chi v) :=
        ⟨fun S f => _, fun _ _ => Iff.rfl⟩
      have chi_app : ∀ u v : (V ⊕ V), (chi u : (V ⊕ V) → ℤ) v = if v = u then 1 else 0 := by
        intro u v; simp [chi, Pi.single_apply]
      -- the core exchange lemma
      have core : ∀ (S : Set ((V ⊕ V) → ℤ)) (f : ((V ⊕ V) → ℤ) → ℝ), E S f → ∀ (a b : (V ⊕ V)), a ≠ b → ∀ (c : ℝ)
          (X Y : (V ⊕ V) → ℤ), X ∈ S → Y ∈ S → ∀ u : (V ⊕ V), 0 < X u - Y u + (chi a u - chi b u) →
          ∃ v : (V ⊕ V), X v - Y v + (chi a v - chi b v) < 0 ∧
            ∃ x2 ∈ S, ∃ y2 ∈ S, ∃ i j : ℤ, (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) ∧
              x2 = X - chi u + chi v + i • (chi a - chi b) ∧
              y2 = Y + chi u - chi v - j • (chi a - chi b) ∧
              f X + f Y ≤ f x2 + f y2 + ((i : ℝ) - j) * c := by
        intro S f hEf a b hab c X Y hX hY u hu
        rw [hE] at hEf
        have hba : b ≠ a := hab.symm
        have haa : (chi a : (V ⊕ V) → ℤ) a = 1 := by simp [chi_app]
        have hbb : (chi b : (V ⊕ V) → ℤ) b = 1 := by simp [chi_app]
        have hab0 : (chi a : (V ⊕ V) → ℤ) b = 0 := by simp [chi_app, hba]
        have hba0 : (chi b : (V ⊕ V) → ℤ) a = 0 := by simp [chi_app, hab]
        have huu : (chi u : (V ⊕ V) → ℤ) u = 1 := by simp [chi_app]
        by_cases h1 : Y u < X u
        · obtain ⟨v, hv, hx1, hy1, hf1⟩ := hEf X hX Y hY u h1
          by_cases hDv : X v - Y v + (chi a v - chi b v) < 0
          · exact ⟨v, hDv, _, hx1, _, hy1, 0, 0, by simp, by simp, by simp, by simp, by simpa using hf1⟩
          -- now v = a
          have hva : v = a := by
            by_contra hne
            have : (chi a : (V ⊕ V) → ℤ) v = 0 := by simp [chi_app, hne]
            have h2 : 0 ≤ (chi b : (V ⊕ V) → ℤ) v := by rw [chi_app]; split_ifs <;> simp
            omega
          subst hva
          rw [haa, hba0] at hDv
          have hua : u ≠ v := by rintro rfl; omega
          by_cases hDb : X b - Y b + (chi v b - chi b b) < 0
          · refine ⟨b, hDb, _, hx1, _, hy1, 1, 1, by simp, by simp, ?_, ?_, by simpa using hf1⟩
            · module
            · module
          rw [hab0, hbb] at hDb
          by_cases hub : u = b
          · subst hub
            rw [hab0, hbb] at hu
            have hx1v : X v - chi u v + chi v v = X v + 1 := by rw [hba0, haa]; ring
            obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hx1 _ hy1 v (by
              simp only [Pi.add_apply, Pi.sub_apply]; rw [hba0, haa]; omega)
            simp only [Pi.add_apply, Pi.sub_apply] at ht
            have htv : t ≠ v := by rintro rfl; rw [hba0, haa] at ht; omega
            have hcv : (chi v : (V ⊕ V) → ℤ) t = 0 := by simp [chi_app, htv]
            have htu : t ≠ u := by rintro rfl; rw [hab0, hbb] at ht; omega
            have hcu : (chi u : (V ⊕ V) → ℤ) t = 0 := by simp [chi_app, htu]
            rw [hcv, hcu] at ht
            refine ⟨t, by rw [hcv, hcu]; omega, _, hx2, _, hy2, 0, 0, by simp, by simp, ?_, ?_, ?_⟩
            · module
            · module
            · simp only [Int.cast_zero, sub_self, zero_mul, add_zero]; linarith
          -- general case
          have huv0 : (chi u : (V ⊕ V) → ℤ) v = 0 := by simp [chi_app, hua.symm]
          have hub0 : (chi u : (V ⊕ V) → ℤ) b = 0 := by simp [chi_app, Ne.symm hub]
          have hvu0 : (chi v : (V ⊕ V) → ℤ) u = 0 := by simp [chi_app, hua]
          have hbu0 : (chi b : (V ⊕ V) → ℤ) u = 0 := by simp [chi_app, hub]
          obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hx1 _ hy1 b (by
              simp only [Pi.add_apply, Pi.sub_apply]; rw [hub0, hab0]; omega)
          simp only [Pi.add_apply, Pi.sub_apply] at ht
          have htv : t ≠ v := by rintro rfl; rw [huv0, haa] at ht; omega
          have htb : t ≠ b := by rintro rfl; rw [hub0, hab0] at ht; omega
          have hcv : (chi v : (V ⊕ V) → ℤ) t = 0 := by simp [chi_app, htv]
          have hcb : (chi b : (V ⊕ V) → ℤ) t = 0 := by simp [chi_app, htb]
          by_cases htu : t = u
          swap
          · have hcu : (chi u : (V ⊕ V) → ℤ) t = 0 := by simp [chi_app, htu]
            rw [hcv, hcu] at ht
            refine ⟨t, by rw [hcv, hcb]; omega, _, hx2, _, hy2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
            · module
            · module
            · simp only [sub_self, zero_mul, add_zero]; linarith
          subst htu
          rw [hcv, huu] at ht
          -- X + c ∈ S
          have hXc : X + (chi v - chi b) ∈ S := by
            convert hx2 using 1; module
          -- the final exchange
          have key : ∀ s : (V ⊕ V), s ≠ t → s ≠ v → s ≠ b → X - chi b + chi s ∈ S →
              (X - chi t + chi s + (chi v - chi b) ∈ S ∧
                f (X - chi b + chi s) + f (X - chi t + chi v) ≤
                  f X + f (X - chi t + chi s + (chi v - chi b))) ∨
              (X - chi t + chi s ∈ S ∧
                f (X - chi b + chi s) + f (X - chi t + chi v) ≤
                  f (X + (chi v - chi b)) + f (X - chi t + chi s)) := by
            intro s hst hsv hsb hs
            have e1 : (chi s : (V ⊕ V) → ℤ) s = 1 := by simp [chi_app]
            have e2 : (chi b : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hsb]
            have e3 : (chi t : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hst]
            have e4 : (chi v : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hsv]
            obtain ⟨r, hr, hr1, hr2, hr3⟩ := hEf _ hs _ hx1 s (by
              simp only [Pi.add_apply, Pi.sub_apply]; rw [e1, e2, e3, e4]; omega)
            simp only [Pi.add_apply, Pi.sub_apply] at hr
            by_cases hrb : r = b
            · subst hrb
              left
              have q1 : X - chi r + chi s - chi s + chi r = X := by module
              have q2 : X - chi t + chi v + chi s - chi r = X - chi t + chi s + (chi v - chi r) := by
                module
              rw [q1, q2] at hr3
              rw [q2] at hr2
              exact ⟨hr2, hr3⟩
            have hrv : r = v := by
              by_contra hne
              have g1 : (chi b : (V ⊕ V) → ℤ) r = 0 := by simp [chi_app, hrb]
              have g2 : (chi v : (V ⊕ V) → ℤ) r = 0 := by simp [chi_app, hne]
              have g3 : 0 ≤ (chi s : (V ⊕ V) → ℤ) r := by rw [chi_app]; split_ifs <;> simp
              have g4 : 0 ≤ (chi t : (V ⊕ V) → ℤ) r := by rw [chi_app]; split_ifs <;> simp
              omega
            subst hrv
            right
            have q1 : X - chi b + chi s - chi s + chi r = X + (chi r - chi b) := by module
            have q2 : X - chi t + chi r + chi s - chi r = X - chi t + chi s := by
              module
            rw [q1, q2] at hr3
            rw [q2] at hr2
            exact ⟨hr2, hr3⟩
          by_cases hp : f (X + (chi v - chi b)) + c ≤ f X
          · obtain ⟨s, hs, hs1, hs2, hs3⟩ := hEf X hX _ hy1 b (by
              simp only [Pi.add_apply, Pi.sub_apply]; rw [hub0, hab0]; omega)
            simp only [Pi.add_apply, Pi.sub_apply] at hs
            have hst : s ≠ t := by rintro rfl; rw [huu, hvu0] at hs; omega
            have hsv : s ≠ v := by rintro rfl; rw [huv0, haa] at hs; omega
            have hsb : s ≠ b := by rintro rfl; rw [hub0, hab0] at hs; omega
            have e2 : (chi b : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hsb]
            have e3 : (chi t : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hst]
            have e4 : (chi v : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hsv]
            rw [e3, e4] at hs
            refine ⟨s, by rw [e4, e2]; omega, ?_⟩
            rcases key s hst hsv hsb hs1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
            · refine ⟨_, k1, _, hs2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
              · module
              · module
              · simp only [sub_self, zero_mul, add_zero]; linarith
            · refine ⟨_, k1, _, hs2, 0, 1, by simp, by simp, ?_, ?_, ?_⟩
              · module
              · module
              · push_cast; linarith
          · obtain ⟨s, hs, hs1, hs2, hs3⟩ := hEf _ hXc _ hy1 v (by
              simp only [Pi.add_apply, Pi.sub_apply]; rw [huv0, haa, hba0]; omega)
            simp only [Pi.add_apply, Pi.sub_apply] at hs
            have hst : s ≠ t := by rintro rfl; rw [huu, hvu0, hbu0] at hs; omega
            have hsv : s ≠ v := by rintro rfl; rw [huv0, haa, hba0] at hs; omega
            have hsb : s ≠ b := by rintro rfl; rw [hub0, hab0, hbb] at hs; omega
            have e2 : (chi b : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hsb]
            have e3 : (chi t : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hst]
            have e4 : (chi v : (V ⊕ V) → ℤ) s = 0 := by simp [chi_app, hsv]
            rw [e2, e3, e4] at hs
            have q : X + (chi v - chi b) - chi v + chi s = X - chi b + chi s := by module
            rw [q] at hs1 hs3
            refine ⟨s, by rw [e4, e2]; omega, ?_⟩
            rcases key s hst hsv hsb hs1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
            · refine ⟨_, k1, _, hs2, 1, 0, by simp, by simp, ?_, ?_, ?_⟩
              · module
              · module
              · push_cast; linarith
            · refine ⟨_, k1, _, hs2, 0, 0, by simp, by simp, ?_, ?_, ?_⟩
              · module
              · module
              · push_cast; linarith
        · have hua : u = a := by
            by_contra hne
            have : (chi a : (V ⊕ V) → ℤ) u = 0 := by simp [chi_app, hne]
            have h2 : 0 ≤ (chi b : (V ⊕ V) → ℤ) u := by rw [chi_app]; split_ifs <;> simp
            omega
          subst hua
          rw [haa, hba0] at hu
          by_cases hDb : X b - Y b + (chi u b - chi b b) < 0
          · refine ⟨b, hDb, _, hX, _, hY, 1, 1, by simp, by simp, ?_, ?_, by simp⟩
            · module
            · module
          rw [hab0, hbb] at hDb
          obtain ⟨t, ht, hx2, hy2, hf2⟩ := hEf _ hX _ hY b (by omega)
          have htv : t ≠ u := by rintro rfl; omega
          have htb : t ≠ b := by rintro rfl; omega
          have hcv : (chi u : (V ⊕ V) → ℤ) t = 0 := by simp [chi_app, htv]
          have hcb : (chi b : (V ⊕ V) → ℤ) t = 0 := by simp [chi_app, htb]
          refine ⟨t, by rw [hcv, hcb]; omega, _, hx2, _, hy2, 1, 1, by simp, by simp, ?_, ?_, ?_⟩
          · module
          · module
          · simp only [sub_self, zero_mul, add_zero]; linarith
      obtain ⟨M, hM⟩ : ∃ M : (((V ⊕ V) → ℤ) → ℝ → Prop) → Prop, ∀ R, M R ↔
          ∃ f : ((V ⊕ V) → ℤ) → ℝ, (∀ z r, R z r → r ≤ f z ∧ R z (f z)) ∧ E {z | ∃ r, R z r} f :=
        ⟨fun R => _, fun _ => Iff.rfl⟩
      have unit : ∀ R, M R → ∀ (a b : (V ⊕ V)) (c : ℝ),
          M (fun z r => R z r ∨ R (z + (chi a - chi b)) (r - c)) := by
        intro R hMR a b c
        rw [hM] at hMR ⊢
        obtain ⟨f, hf, hEf⟩ := hMR
        set S : Set ((V ⊕ V) → ℤ) := {z | ∃ r, R z r} with hS
        set d : (V ⊕ V) → ℤ := chi a - chi b with hd
        have hSf : ∀ z, z ∈ S → R z (f z) := fun z ⟨r, hr⟩ => (hf z r hr).2
        obtain ⟨g, hg1, hg2, hg3⟩ : ∃ g : ((V ⊕ V) → ℤ) → ℝ, (∀ z ∈ S, f z ≤ g z) ∧
            (∀ z, z + d ∈ S → f (z + d) + c ≤ g z) ∧
            (∀ z, (z ∈ S ∨ z + d ∈ S) → (z ∈ S ∧ g z = f z) ∨ (z + d ∈ S ∧ g z = f (z + d) + c)) := by
          refine ⟨fun z => if z ∈ S then if z + d ∈ S then max (f z) (f (z + d) + c) else f z
            else f (z + d) + c, ?_, ?_, ?_⟩
          · intro z hz
            simp only [hz, if_true]
            split_ifs
            · exact le_max_left _ _
            · exact le_rfl
          · intro z hz
            simp only [hz, if_true]
            split_ifs
            · exact le_max_right _ _
            · exact le_rfl
          · intro z hz
            by_cases h1 : z ∈ S
            · by_cases h2 : z + d ∈ S
              · simp only [h1, h2, if_true, true_and]
                rcases max_choice (f z) (f (z + d) + c) with h | h
                · left; exact h
                · right; exact h
              · left; simp [h1, h2]
            · have h2 : z + d ∈ S := by tauto
              right; simp [h1, h2]
        have hS' : {z | ∃ r, R z r ∨ R (z + d) (r - c)} = {z | z ∈ S ∨ z + d ∈ S} := by
          ext z
          constructor
          · rintro ⟨r, h | h⟩
            · exact Or.inl ⟨r, h⟩
            · exact Or.inr ⟨_, h⟩
          · rintro (⟨r, h⟩ | ⟨r, h⟩)
            · exact ⟨r, Or.inl h⟩
            · exact ⟨r + c, Or.inr (by simpa using h)⟩
        refine ⟨g, ?_, ?_⟩
        · have hatt : ∀ z, (z ∈ S ∨ z + d ∈ S) → R z (g z) ∨ R (z + d) (g z - c) := by
            intro z hz
            rcases hg3 z hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left; rw [h2]; exact hSf z h1
            · right; rw [h2]; simpa using hSf _ h1
          rintro z r (h | h)
          · have hz : z ∈ S := ⟨r, h⟩
            exact ⟨(hf z r h).1.trans (hg1 z hz), hatt z (Or.inl hz)⟩
          · have hz : z + d ∈ S := ⟨_, h⟩
            have h1 := (hf _ _ h).1
            have h2 := hg2 z hz
            exact ⟨by linarith, hatt z (Or.inr hz)⟩
        · rw [hS']
          have hgz : ∀ z z2, z2 ∈ S → ∀ i : ℤ, (i = 0 ∨ i = 1) → z2 = z + i • d →
              (z ∈ {z | z ∈ S ∨ z + d ∈ S}) ∧ f z2 + i * c ≤ g z := by
            rintro z z2 hz2 i (rfl | rfl) rfl
            · simp only [zero_smul, add_zero] at hz2 ⊢
              exact ⟨Or.inl hz2, by simpa using hg1 z hz2⟩
            · simp only [one_smul] at hz2 ⊢
              exact ⟨Or.inr hz2, by simpa using hg2 z hz2⟩
          by_cases hab : a = b
          · have hd0 : d = 0 := by rw [hd, hab, sub_self]
            have hgf : ∀ z ∈ S, g z = f z + max 0 c := by
              intro z hz
              have h1 := hg1 z hz
              have h2 := hg2 z (by simpa [hd0] using hz)
              have h3 := hg3 z (Or.inl hz)
              rw [hd0, add_zero] at h2 h3
              rcases le_total 0 c with hc | hc
              · rw [max_eq_right hc]
                rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
              · rw [max_eq_left hc]
                rcases h3 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
            have hSS : {z | z ∈ S ∨ z + d ∈ S} = S := by
              ext z; simp [hd0]
            rw [hSS]
            rw [hE] at hEf ⊢
            intro x hx y hy u hu
            obtain ⟨v, hv, h1, h2, h3⟩ := hEf x hx y hy u hu
            refine ⟨v, hv, h1, h2, ?_⟩
            rw [hgf _ hx, hgf _ hy, hgf _ h1, hgf _ h2]
            linarith
          have hc1 := core S f hEf a b hab c
          have hc2 := core S f hEf b a (Ne.symm hab) (-c)
          rw [hE] at hEf ⊢
          intro x hx y hy u hu
          have hdv : ∀ v, d v = chi a v - chi b v := fun v => by rw [hd]; rfl
          rcases hg3 x hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hg3 y hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
          · obtain ⟨v, hv, h1, h2, h3⟩ := hEf x hx1 y hy1 u hu
            obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ h1 0 (by simp) (by simp)
            obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ h2 0 (by simp) (by simp)
            refine ⟨v, hv, p1, q1, ?_⟩
            push_cast at p2 q2
            linarith
          · obtain ⟨v, hv, X2, hX2, Y2, hY2, i, j, hi, hj, eX, eY, hle⟩ := hc1 x (y + d) hx1 hy1 u (by
              rw [Pi.add_apply, hdv]; linarith)
            rw [Pi.add_apply, hdv] at hv
            obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ hX2 i hi eX
            obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ hY2 (1 - j) (by omega) (by
              rw [eY, ← hd]; module)
            refine ⟨v, by linarith, p1, q1, ?_⟩
            push_cast at p2 q2
            rw [hx2, hy2]
            linarith
          · obtain ⟨v, hv, X2, hX2, Y2, hY2, i, j, hi, hj, eX, eY, hle⟩ := hc2 (x + d) y hx1 hy1 u (by
              rw [Pi.add_apply, hdv]; linarith)
            rw [Pi.add_apply, hdv] at hv
            obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ hX2 (1 - i) (by omega) (by
              rw [eX, hd]; module)
            obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ hY2 j hj (by
              rw [eY, hd]; module)
            refine ⟨v, by linarith, p1, q1, ?_⟩
            push_cast at p2 q2
            rw [hx2, hy2]
            linarith
          · obtain ⟨v, hv, h1, h2, h3⟩ := hEf _ hx1 _ hy1 u (by simpa using hu)
            obtain ⟨p1, p2⟩ := hgz (x - chi u + chi v) _ h1 1 (by simp) (by module)
            obtain ⟨q1, q2⟩ := hgz (y + chi u - chi v) _ h2 1 (by simp) (by module)
            refine ⟨v, by simpa using hv, p1, q1, ?_⟩
            push_cast at p2 q2
            rw [hx2, hy2]
            linarith
      have transl : ∀ R, M R → ∀ (e : (V ⊕ V) → ℤ) (c : ℝ), M (fun z r => R (z + e) (r - c)) := by
        intro R hMR e c
        rw [hM] at hMR ⊢
        obtain ⟨f, hf, hEf⟩ := hMR
        refine ⟨fun z => f (z + e) + c, ?_, ?_⟩
        · intro z r h
          obtain ⟨h1, h2⟩ := hf _ _ h
          exact ⟨by linarith, by simpa using h2⟩
        · rw [hE] at hEf ⊢
          have hmem : ∀ z, (z ∈ {z | ∃ r, R (z + e) (r - c)}) ↔ z + e ∈ {z | ∃ r, R z r} := by
            intro z
            constructor
            · rintro ⟨r, h⟩; exact ⟨_, h⟩
            · rintro ⟨r, h⟩; exact ⟨r + c, by simpa using h⟩
          intro x hx y hy u hu
          rw [hmem] at hx hy
          obtain ⟨v, hv, h1, h2, h3⟩ := hEf _ hx _ hy u (by simpa using hu)
          have q1 : x + e - chi u + chi v = x - chi u + chi v + e := by module
          have q2 : y + e + chi u - chi v = y + chi u - chi v + e := by module
          rw [q1, q2] at h3
          rw [q1] at h1
          rw [q2] at h2
          refine ⟨v, by simpa using hv, (hmem _).2 h1, (hmem _).2 h2, ?_⟩
          show _ ≤ (_ : ℝ)
          linarith
      have arc : ∀ R, M R → ∀ (a b : (V ⊕ V)) (c : ℝ) (l k : ℤ), l ≤ k →
          M (fun z r => ∃ t : ℤ, l ≤ t ∧ t ≤ k ∧ R (z + t • (chi a - chi b)) (r - t * c)) := by
        intro R hMR a b c l k hlk
        induction k, hlk using Int.leInduction with
        | base =>
          convert transl R hMR (l • (chi a - chi b)) (l * c) using 3
          rename_i z r
          constructor
          · rintro ⟨t, h1, h2, h3⟩
            obtain rfl : t = l := by omega
            exact h3
          · intro h
            exact ⟨l, le_rfl, le_rfl, h⟩
        | succ k hk ih =>
          convert unit _ ih a b c using 3
          rename_i z r
          constructor
          · rintro ⟨t, h1, h2, h3⟩
            by_cases ht : t ≤ k
            · exact Or.inl ⟨t, h1, ht, h3⟩
            · refine Or.inr ⟨k, hk, le_rfl, ?_⟩
              obtain rfl : t = k + 1 := by omega
              convert h3 using 1
              · module
              · push_cast; ring
          · rintro (⟨t, h1, h2, h3⟩ | ⟨t, h1, h2, h3⟩)
            · exact ⟨t, h1, by omega, h3⟩
            · refine ⟨t + 1, by omega, by omega, ?_⟩
              convert h3 using 1
              · module
              · push_cast; ring
      -- upper bound: any decomposition is ≤ supConv
      have hle : ∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂, ω₁ x₁ + ω₂ x₂ ≤ supConv B₁ ω₁ B₂ ω₂ (x₁ + x₂) := by
        intro x₁ h₁ x₂ h₂
        unfold supConv
        have hbdd : BddAbove (Set.range fun q : {q : (V → ℤ) × (V → ℤ) //
            q.1 ∈ B₁ ∧ q.2 ∈ B₂ ∧ q.1 + q.2 = x₁ + x₂} => ω₁ q.1.1 + ω₂ q.1.2) := by
          refine ⟨(B₁ ×ˢ B₂).sup' ⟨(x₁, x₂), Finset.mem_product.2 ⟨h₁, h₂⟩⟩
            (fun q => ω₁ q.1 + ω₂ q.2), ?_⟩
          rintro _ ⟨q, rfl⟩
          exact Finset.le_sup' (fun q : (V → ℤ) × (V → ℤ) => ω₁ q.1 + ω₂ q.2)
            (Finset.mem_product.2 ⟨q.2.1, q.2.2.1⟩)
        exact le_ciSup (f := fun q : {q : (V → ℤ) × (V → ℤ) //
            q.1 ∈ B₁ ∧ q.2 ∈ B₂ ∧ q.1 + q.2 = x₁ + x₂} => ω₁ q.1.1 + ω₂ q.1.2) hbdd
          ⟨(x₁, x₂), h₁, h₂, rfl⟩
      -- attainment
      have hatt : ∀ x ∈ minkSum B₁ B₂, ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₂, x₁ + x₂ = x ∧
          supConv B₁ ω₁ B₂ ω₂ x = ω₁ x₁ + ω₂ x₂ := by
        intro x hx
        have hx' : x ∈ (B₁ ×ˢ B₂).image (fun q => q.1 + q.2) := by
          unfold minkSum at hx; convert hx
        obtain ⟨q0, hq0, hq0x⟩ := Finset.mem_image.1 hx'
        have hne : ((B₁ ×ˢ B₂).filter (fun q => q.1 + q.2 = x)).Nonempty :=
          ⟨q0, Finset.mem_filter.2 ⟨hq0, hq0x⟩⟩
        obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image _ (fun q : (V → ℤ) × (V → ℤ) =>
          ω₁ q.1 + ω₂ q.2) hne
        obtain ⟨hqB, hqx⟩ := Finset.mem_filter.1 hq
        obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hqB
        refine ⟨q.1, hq1, q.2, hq2, hqx, le_antisymm ?_ ?_⟩
        · unfold supConv
          have : Nonempty {q : (V → ℤ) × (V → ℤ) // q.1 ∈ B₁ ∧ q.2 ∈ B₂ ∧ q.1 + q.2 = x} :=
            ⟨⟨q, hq1, hq2, hqx⟩⟩
          refine ciSup_le ?_
          rintro ⟨r, hr1, hr2, hrx⟩
          exact hmax r (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hr1, hr2⟩, hrx⟩)
        · have := hle q.1 hq1 q.2 hq2
          rwa [hqx] at this
      have hmem : ∀ x₁ ∈ B₁, ∀ x₂ ∈ B₂, x₁ + x₂ ∈ minkSum B₁ B₂ := by
        intro x₁ h₁ x₂ h₂
        unfold minkSum
        convert Finset.mem_image_of_mem (fun q : (V → ℤ) × (V → ℤ) => q.1 + q.2)
          ((Finset.mem_product (p := (x₁, x₂))).2 ⟨h₁, h₂⟩)
      have cV : ∀ a b : V, (chi a : V → ℤ) b = if b = a then 1 else 0 := by
        intro a b; simp [chi, Pi.single_apply]
      obtain ⟨R0, hR0⟩ : ∃ R0 : ((V ⊕ V) → ℤ) → ℝ → Prop, ∀ z r, R0 z r ↔
          ((fun v => z (Sum.inl v)) ∈ B₁ ∧ (fun v => z (Sum.inr v)) ∈ B₂ ∧
            r = ω₁ (fun v => z (Sum.inl v)) + ω₂ (fun v => z (Sum.inr v))) :=
        ⟨fun z r => _, fun _ _ => Iff.rfl⟩
      have hM0 : M R0 := by
        rw [hM]
        refine ⟨fun z => ω₁ (fun v => z (Sum.inl v)) + ω₂ (fun v => z (Sum.inr v)), ?_, ?_⟩
        · intro z r h
          rw [hR0] at h ⊢
          exact ⟨h.2.2.le, h.1, h.2.1, rfl⟩
        · have hmem0 : ∀ z, (z ∈ {z | ∃ r, R0 z r}) ↔
              ((fun v => z (Sum.inl v)) ∈ B₁ ∧ (fun v => z (Sum.inr v)) ∈ B₂) := by
            intro z
            constructor
            · rintro ⟨r, h⟩
              rw [hR0] at h
              exact ⟨h.1, h.2.1⟩
            · rintro ⟨h1, h2⟩
              exact ⟨_, (hR0 _ _).2 ⟨h1, h2, rfl⟩⟩
          rw [hE]
          intro x hx y hy u hu
          rw [hmem0] at hx hy
          rcases u with u | u
          · obtain ⟨v, hv, h1, h2, h3⟩ := hω₁ _ hx.1 _ hy.1 u (by simp only [Pi.sub_apply]; omega)
            have e1 : (fun t => (x - chi (Sum.inl u) + chi (Sum.inl v) : V ⊕ V → ℤ) (Sum.inl t)) =
                (fun t => x (Sum.inl t)) - chi u + chi v := by
              funext t; simp [chi_app, cV]
            have e2 : (fun t => (y + chi (Sum.inl u) - chi (Sum.inl v) : V ⊕ V → ℤ) (Sum.inl t)) =
                (fun t => y (Sum.inl t)) + chi u - chi v := by
              funext t; simp [chi_app, cV]
            have e3 : (fun t => (x - chi (Sum.inl u) + chi (Sum.inl v) : V ⊕ V → ℤ) (Sum.inr t)) =
                (fun t => x (Sum.inr t)) := by
              funext t; simp [chi_app]
            have e4 : (fun t => (y + chi (Sum.inl u) - chi (Sum.inl v) : V ⊕ V → ℤ) (Sum.inr t)) =
                (fun t => y (Sum.inr t)) := by
              funext t; simp [chi_app]
            simp only [Pi.sub_apply] at hv
            refine ⟨Sum.inl v, by omega, (hmem0 _).2 ⟨by rw [e1]; exact h1, by rw [e3]; exact hx.2⟩,
              (hmem0 _).2 ⟨by rw [e2]; exact h2, by rw [e4]; exact hy.2⟩, ?_⟩
            try dsimp only
            rw [e1, e2, e3, e4]; linarith
          · obtain ⟨v, hv, h1, h2, h3⟩ := hω₂ _ hx.2 _ hy.2 u (by simp only [Pi.sub_apply]; omega)
            have e1 : (fun t => (x - chi (Sum.inr u) + chi (Sum.inr v) : V ⊕ V → ℤ) (Sum.inr t)) =
                (fun t => x (Sum.inr t)) - chi u + chi v := by
              funext t; simp [chi_app, cV]
            have e2 : (fun t => (y + chi (Sum.inr u) - chi (Sum.inr v) : V ⊕ V → ℤ) (Sum.inr t)) =
                (fun t => y (Sum.inr t)) + chi u - chi v := by
              funext t; simp [chi_app, cV]
            have e3 : (fun t => (x - chi (Sum.inr u) + chi (Sum.inr v) : V ⊕ V → ℤ) (Sum.inl t)) =
                (fun t => x (Sum.inl t)) := by
              funext t; simp [chi_app]
            have e4 : (fun t => (y + chi (Sum.inr u) - chi (Sum.inr v) : V ⊕ V → ℤ) (Sum.inl t)) =
                (fun t => y (Sum.inl t)) := by
              funext t; simp [chi_app]
            simp only [Pi.sub_apply] at hv
            refine ⟨Sum.inr v, by omega, (hmem0 _).2 ⟨by rw [e3]; exact hx.1, by rw [e1]; exact h1⟩,
              (hmem0 _).2 ⟨by rw [e4]; exact hy.1, by rw [e2]; exact h2⟩, ?_⟩
            try dsimp only
            rw [e1, e2, e3, e4]; linarith
      obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ x₂ ∈ B₂, ∀ v, -K ≤ x₂ v ∧ x₂ v ≤ K := by
        refine ⟨∑ x ∈ B₂, ∑ v, |x v|, fun x₂ h₂ v => abs_le.1 ?_⟩
        calc |x₂ v| ≤ ∑ w, |x₂ w| :=
              Finset.single_le_sum (f := fun w => |x₂ w|) (fun w _ => abs_nonneg _) (Finset.mem_univ v)
          _ ≤ ∑ x ∈ B₂, ∑ w, |x w| :=
              Finset.single_le_sum (f := fun x : V → ℤ => ∑ w, |x w|)
                (fun x _ => Finset.sum_nonneg (fun w _ => abs_nonneg _)) h₂
      have hK0 : -K ≤ K := by
        obtain ⟨x₂, h₂⟩ := hB₂.1
        obtain ⟨v⟩ := ‹Nonempty V›
        exact (hK x₂ h₂ v).1.trans (hK x₂ h₂ v).2
      have arcs : ∀ s : Finset V, M (fun z r => ∃ φ : V → ℤ, (∀ a ∈ s, -K ≤ φ a ∧ φ a ≤ K) ∧
          R0 (z + ∑ a ∈ s, φ a • (chi (Sum.inr a) - chi (Sum.inl a))) r) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using hM0
        | insert a s has ih =>
          convert arc _ ih (Sum.inr a) (Sum.inl a) 0 (-K) K hK0 using 3
          rename_i z r
          constructor
          · rintro ⟨φ, h1, h2⟩
            refine ⟨φ a, (h1 a (by simp)).1, (h1 a (by simp)).2, φ,
              fun b hb => h1 b (by simp [hb]), ?_⟩
            rw [Finset.sum_insert has] at h2
            convert h2 using 1
            · rw [add_assoc]
            · simp
          · rintro ⟨t, h1, h2, φ, h3, h4⟩
            refine ⟨Function.update φ a t, ?_, ?_⟩
            · intro b hb
              by_cases hba : b = a
              · subst hba; simp [h1, h2]
              · rw [Function.update_of_ne hba]
                exact h3 b (by simpa [hba] using hb)
            · rw [Finset.sum_insert has, Function.update_self]
              have e1 : ∀ b ∈ s, Function.update φ a t b = φ b := by
                intro b hb
                apply Function.update_of_ne
                rintro rfl; exact has hb
              rw [Finset.sum_congr rfl (fun b hb => by rw [e1 b hb])]
              convert h4 using 1
              · rw [add_assoc]
              · simp
      have hfin := arcs Finset.univ
      rw [hM] at hfin
      obtain ⟨f, hf, hEf⟩ := hfin
      rw [hE] at hEf
      obtain ⟨emb, hemb⟩ : ∃ emb : (V → ℤ) → (V ⊕ V) → ℤ, ∀ x, emb x = Sum.elim x 0 :=
        ⟨_, fun _ => rfl⟩
      have hsum : ∀ (φ : V → ℤ) (t : V),
          (∑ a, φ a • (chi (Sum.inr a) - chi (Sum.inl a)) : V ⊕ V → ℤ) (Sum.inl t) = - φ t ∧
          (∑ a, φ a • (chi (Sum.inr a) - chi (Sum.inl a)) : V ⊕ V → ℤ) (Sum.inr t) = φ t := by
        intro φ t
        constructor <;> simp [Finset.sum_apply, chi_app]
      have hRe : ∀ x r, (∃ φ : V → ℤ, (∀ a ∈ Finset.univ, -K ≤ φ a ∧ φ a ≤ K) ∧
          R0 (emb x + ∑ a ∈ Finset.univ, φ a • (chi (Sum.inr a) - chi (Sum.inl a))) r) ↔
          ∃ x₁ ∈ B₁, ∃ x₂ ∈ B₂, x₁ + x₂ = x ∧ r = ω₁ x₁ + ω₂ x₂ := by
        intro x r
        have q1 : ∀ φ : V → ℤ, (fun v => (emb x + ∑ a, φ a • (chi (Sum.inr a) - chi (Sum.inl a)) :
            V ⊕ V → ℤ) (Sum.inl v)) = x - φ := by
          intro φ; funext v; rw [Pi.add_apply, (hsum φ v).1, hemb]; simp; ring
        have q2 : ∀ φ : V → ℤ, (fun v => (emb x + ∑ a, φ a • (chi (Sum.inr a) - chi (Sum.inl a)) :
            V ⊕ V → ℤ) (Sum.inr v)) = φ := by
          intro φ; funext v; rw [Pi.add_apply, (hsum φ v).2, hemb]; simp
        constructor
        · rintro ⟨φ, -, h⟩
          rw [hR0, q1, q2] at h
          exact ⟨x - φ, h.1, φ, h.2.1, by abel, h.2.2⟩
        · rintro ⟨x₁, h1, x₂, h2, rfl, rfl⟩
          refine ⟨x₂, fun a _ => hK x₂ h2 a, ?_⟩
          rw [hR0, q1, q2]
          simp only [add_sub_cancel_right]
          exact ⟨h1, h2, by first | trivial | rfl⟩
      have hSmem : ∀ x ∈ minkSum B₁ B₂, ∃ φ : V → ℤ, (∀ a ∈ Finset.univ, -K ≤ φ a ∧ φ a ≤ K) ∧
          R0 (emb x + ∑ a ∈ Finset.univ, φ a • (chi (Sum.inr a) - chi (Sum.inl a)))
            (supConv B₁ ω₁ B₂ ω₂ x) := by
        intro x hx
        obtain ⟨x₁, h1, x₂, h2, hx12, hv⟩ := hatt x hx
        exact (hRe x _).2 ⟨x₁, h1, x₂, h2, hx12, hv⟩
      have hval : ∀ x ∈ minkSum B₁ B₂, f (emb x) = supConv B₁ ω₁ B₂ ω₂ x := by
        intro x hx
        obtain ⟨hle1, hR1⟩ := hf _ _ (hSmem x hx)
        obtain ⟨x₁, h1, x₂, h2, rfl, hr⟩ := (hRe _ _).1 hR1
        have := hle x₁ h1 x₂ h2
        linarith
      have hback : ∀ x, (∃ r, ∃ φ : V → ℤ, (∀ a ∈ Finset.univ, -K ≤ φ a ∧ φ a ≤ K) ∧
          R0 (emb x + ∑ a ∈ Finset.univ, φ a • (chi (Sum.inr a) - chi (Sum.inl a))) r) →
          x ∈ minkSum B₁ B₂ := by
        rintro x ⟨r, h⟩
        obtain ⟨x₁, h1, x₂, h2, rfl, -⟩ := (hRe _ _).1 h
        exact hmem _ h1 _ h2
      intro x hx y hy u hu
      have hcomp : ∀ (x : V → ℤ) (a b : V),
          emb x - chi (Sum.inl a) + chi (Sum.inl b) = emb (x - chi a + chi b) ∧
          emb x + chi (Sum.inl a) - chi (Sum.inl b) = emb (x + chi a - chi b) := by
        intro x a b
        constructor <;> (funext t; rcases t with t | t <;> simp [hemb, chi_app, cV])
      obtain ⟨v, hv, h1, h2, h3⟩ := hEf _ ⟨_, hSmem x hx⟩ _ ⟨_, hSmem y hy⟩ (Sum.inl u) (by
        rw [hemb, hemb]; simp only [Sum.elim_inl]; simp only [Pi.sub_apply] at hu; omega)
      rcases v with v | v
      · rw [hemb, hemb] at hv
        simp only [Sum.elim_inl] at hv
        rw [(hcomp x u v).1] at h1 h3
        rw [(hcomp y u v).2] at h2 h3
        have m1 := hback _ h1
        have m2 := hback _ h2
        refine ⟨v, by simp only [Pi.sub_apply]; omega, m1, m2, ?_⟩
        rw [← hval _ hx, ← hval _ hy, ← hval _ m1, ← hval _ m2]
        exact h3
      · rw [hemb, hemb] at hv
        simp at hv
