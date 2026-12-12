-- Prove2me | solution 1 for NonAbelianSidonDichotomy.sp1_steps_d_to_f_and_q8_iso
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:01:51.284115+00:00
-- url     : https://prove2.me/submissions/b07d364b-3986-4d88-8812-a97912b7f3c9

import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
import Theorems.hex_12.hex_dc.Thm_NonAbelianSidonDichotomy_allFin_iff
import Theorems.hex_bf.hex_20.Thm_NonAbelianSidonDichotomy_fin8_cases
import Theorems.hex_13.hex_15.Thm_NonAbelianSidonDichotomy_mul_right_cancel
import Theorems.hex_e5.hex_b1.Thm_NonAbelianSidonDichotomy_q8Embed_hom
import Theorems.hex_33.hex_49.Thm_NonAbelianSidonDichotomy_sp1_structure_theorems

open NonAbelianSidonDichotomy

theorem solution {n : Nat} (Gops : GroupOps (Fin n))
    (hsp : ∀ x y : Fin n, Gops.mul x y ≠ Gops.mul y x → Gops.mul x x = Gops.mul y y)
    (i j : Fin n) (hij : Gops.mul i j ≠ Gops.mul j i) :
    let c := Gops.mul i i
    let k := Gops.mul i j
    let E : Fin n → Bool := buildCenterComplement Gops c n (Nat.le_refl n)
    (∀ y u : Fin n, Gops.mul i y = Gops.mul y i → Gops.mul y u ≠ Gops.mul u y →
      IsCentral Gops (Gops.mul i y)) ∧
    (∀ g : Fin n, Gops.mul (Gops.mul g i) (Gops.inv g) = i ∨
                  Gops.mul (Gops.mul g i) (Gops.inv g) = Gops.mul i c) ∧
    (∀ a b : Fin 8, q8Embed Gops i j (q8Ops.mul a b) =
      Gops.mul (q8Embed Gops i j a) (q8Embed Gops i j b)) ∧
    (∀ a b : Fin 8, q8Embed Gops i j a = q8Embed Gops i j b → a = b) ∧
    (∀ g : Fin n, IsCentral Gops g ∨ IsCentral Gops (Gops.mul i g) ∨
                  IsCentral Gops (Gops.mul j g) ∨ IsCentral Gops (Gops.mul k g)) ∧
    (E Gops.one = true ∧
     (∀ e : Fin n, E e = true → IsCentral Gops e ∧ Gops.mul e e = Gops.one) ∧
     (∀ e1 e2 : Fin n, E e1 = true → E e2 = true → E (Gops.mul e1 e2) = true) ∧
     (∀ q1 q2 : Fin 8, ∀ e1 e2 : Fin n, E e1 = true → E e2 = true →
       Gops.mul (Gops.mul (q8Embed Gops i j q1) e1) (Gops.mul (q8Embed Gops i j q2) e2) =
       Gops.mul (q8Embed Gops i j (q8Ops.mul q1 q2)) (Gops.mul e1 e2)) ∧
     (∀ q1 q2 : Fin 8, ∀ e1 e2 : Fin n, E e1 = true → E e2 = true →
       Gops.mul (q8Embed Gops i j q1) e1 = Gops.mul (q8Embed Gops i j q2) e2 →
       q1 = q2 ∧ e1 = e2) ∧
     (∀ g : Fin n, ∃ q : Fin 8, ∃ e : Fin n, E e = true ∧ Gops.mul (q8Embed Gops i j q) e = g)) := by
  obtain ⟨hStepA, hStepB, hStepC⟩ := sp1_structure_theorems Gops hsp
  obtain ⟨hc_cent, hc2, hc_ne1, hji⟩ := hStepC i j hij
  let c := Gops.mul i i
  let k := Gops.mul i j
  have hj2 : Gops.mul j j = c := (hsp i j hij).symm
  have hik : Gops.mul i k = Gops.mul j c := by
    change Gops.mul i (Gops.mul i j) = Gops.mul j (Gops.mul i i)
    rw [← Gops.mul_assoc i i j, hc_cent j]
  have hki : Gops.mul k i = j := by
    calc Gops.mul (Gops.mul i j) i
        = Gops.mul i (Gops.mul j i) := Gops.mul_assoc i j i
      _ = Gops.mul i (Gops.mul (Gops.mul i j) c) := by rw [hji]
      _ = Gops.mul (Gops.mul i (Gops.mul i j)) c := (Gops.mul_assoc _ _ _).symm
      _ = Gops.mul (Gops.mul j c) c := by rw [hik]
      _ = j := by rw [Gops.mul_assoc, hc2, Gops.mul_one]
  have hk_ne_i : Gops.mul i k ≠ Gops.mul k i := by
    intro h
    rw [hik, hki] at h
    have h1 : Gops.mul j c = Gops.mul j Gops.one := by rw [Gops.mul_one]; exact h
    exact hc_ne1 (mul_left_cancel Gops h1)
  have hk2 : Gops.mul k k = c := hStepA k i i j (fun h => hk_ne_i h.symm) hij
  have hkj : Gops.mul k j = Gops.mul i c := by
    change Gops.mul (Gops.mul i j) j = Gops.mul i c
    rw [Gops.mul_assoc i j j, hj2]
  have hjk : Gops.mul j k = i := by
    calc Gops.mul j (Gops.mul i j)
        = Gops.mul (Gops.mul j i) j := (Gops.mul_assoc j i j).symm
      _ = Gops.mul (Gops.mul (Gops.mul i j) c) j := by rw [hji]
      _ = Gops.mul (Gops.mul i j) (Gops.mul j c) := by rw [Gops.mul_assoc, hc_cent j]
      _ = Gops.mul i (Gops.mul (Gops.mul j j) c) := by rw [Gops.mul_assoc i j, ← Gops.mul_assoc j j c]
      _ = i := by rw [hj2, hc2, Gops.mul_one]
  have hStepD_gen : ∀ x w y u : Fin n, Gops.mul x w ≠ Gops.mul w x →
      Gops.mul x y = Gops.mul y x → Gops.mul y u ≠ Gops.mul u y →
      IsCentral Gops (Gops.mul x y) := by
    intro x w y u hxw hxy hyu g
    by_cases hcg : Gops.mul (Gops.mul x y) g = Gops.mul g (Gops.mul x y)
    · exact hcg
    · exfalso
      have hx2 : Gops.mul x x = c := hStepA x i w j hxw hij
      have hy2' : Gops.mul y y = c := hStepA y i u j hyu hij
      have hxy_sq : Gops.mul (Gops.mul x y) (Gops.mul x y) = Gops.one := by
        calc Gops.mul (Gops.mul x y) (Gops.mul x y)
            = Gops.mul x (Gops.mul (Gops.mul y x) y) := by rw [Gops.mul_assoc, ← Gops.mul_assoc y x y]
          _ = Gops.mul x (Gops.mul (Gops.mul x y) y) := by rw [← hxy]
          _ = Gops.mul (Gops.mul x x) (Gops.mul y y) := by rw [Gops.mul_assoc x y y, ← Gops.mul_assoc x x]
          _ = Gops.one := by rw [hx2, hy2', hc2]
      have hxy_c : Gops.mul (Gops.mul x y) (Gops.mul x y) = c :=
        hStepA (Gops.mul x y) i g j hcg hij
      rw [hxy_sq] at hxy_c
      exact hc_ne1 hxy_c.symm
  have hStepD : ∀ y u : Fin n, Gops.mul i y = Gops.mul y i → Gops.mul y u ≠ Gops.mul u y →
      IsCentral Gops (Gops.mul i y) :=
    fun y u hiy hyu => hStepD_gen i j y u hij hiy hyu
  have hStepE : ∀ g : Fin n, Gops.mul (Gops.mul g i) (Gops.inv g) = i ∨
                             Gops.mul (Gops.mul g i) (Gops.inv g) = Gops.mul i c := by
    intro g
    by_cases hgi : Gops.mul i g = Gops.mul g i
    · left
      rw [← hgi, Gops.mul_assoc, Gops.mul_inv, Gops.mul_one]
    · right
      have hlaw := (hStepC i g hgi).2.2.2
      rw [hlaw, Gops.mul_assoc, hc_cent (Gops.inv g), ← Gops.mul_assoc (Gops.mul i g) (Gops.inv g) c,
          Gops.mul_assoc i g (Gops.inv g), Gops.mul_inv, Gops.mul_one]
  have hHom : ∀ a b : Fin 8,
      q8Embed Gops i j (q8Ops.mul a b) = Gops.mul (q8Embed Gops i j a) (q8Embed Gops i j b) :=
    q8Embed_hom Gops i j hc_cent hc2 hj2 hk2 hji hik hki hjk hkj
  have hKernel : ∀ q : Fin 8, q8Embed Gops i j q = Gops.one → q = ⟨0, by decide⟩ := by
    refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro _; rfl
    · intro hq; exact False.elim (hc_ne1 hq)
    · intro hq; exfalso; dsimp [q8Embed] at hq
      exact hij (by rw [hq, Gops.one_mul, Gops.mul_one])
    · intro hq; exfalso; dsimp [q8Embed] at hq
      have hi_eq : i = c := by
        have h1 := congrArg (fun x => Gops.mul x c) hq
        rw [Gops.mul_assoc, hc2, Gops.mul_one, Gops.one_mul] at h1; exact h1
      exact hij (by rw [hi_eq]; exact hc_cent j)
    · intro hq; exfalso; dsimp [q8Embed] at hq
      exact hij (by rw [hq, Gops.one_mul, Gops.mul_one])
    · intro hq; exfalso; dsimp [q8Embed] at hq
      have hj_eq : j = c := by
        have h1 := congrArg (fun x => Gops.mul x c) hq
        rw [Gops.mul_assoc, hc2, Gops.mul_one, Gops.one_mul] at h1; exact h1
      exact hij (by rw [hj_eq]; exact (hc_cent i).symm)
    · intro hq; exfalso; dsimp [q8Embed] at hq
      have hki_eq : Gops.mul i k = Gops.mul k i := by
        change Gops.mul i (Gops.mul i j) = Gops.mul (Gops.mul i j) i
        rw [hq, Gops.one_mul, Gops.mul_one]
      exact hk_ne_i hki_eq
    · intro hq; exfalso; dsimp [q8Embed] at hq
      have hk_eq : k = c := by
        have h1 := congrArg (fun x => Gops.mul x c) hq
        rw [Gops.mul_assoc, hc2, Gops.mul_one, Gops.one_mul] at h1; exact h1
      exact hk_ne_i (by rw [hk_eq]; exact (hc_cent i).symm)
  have hInj : ∀ a b : Fin 8, q8Embed Gops i j a = q8Embed Gops i j b → a = b := by
    intro a b hab
    have hinv_hom : ∀ q : Fin 8, q8Embed Gops i j (q8Ops.inv q) = Gops.inv (q8Embed Gops i j q) := by
      intro q; apply inv_unique Gops; rw [← hHom, q8Ops.mul_inv]; rfl
    have hk0 : q8Embed Gops i j (q8Ops.mul a (q8Ops.inv b)) = Gops.one := by
      rw [hHom, hinv_hom, hab, Gops.mul_inv]
    have hq0 := hKernel _ hk0
    have h1 : q8Ops.mul a (q8Ops.inv b) = q8Ops.mul b (q8Ops.inv b) := by
      rw [hq0, q8Ops.mul_inv]; rfl
    exact mul_right_cancel q8Ops h1
  have h4Coset : ∀ g : Fin n, IsCentral Gops g ∨ IsCentral Gops (Gops.mul i g) ∨
      IsCentral Gops (Gops.mul j g) ∨ IsCentral Gops (Gops.mul k g) := by
    intro g
    by_cases hgi : Gops.mul i g = Gops.mul g i
    · by_cases hgj : Gops.mul j g = Gops.mul g j
      · left
        intro u
        by_cases hgu : Gops.mul g u = Gops.mul u g
        · exact hgu
        · exfalso
          have hig_cent := hStepD g u hgi hgu
          have h1 := hig_cent j
          have h2 : Gops.mul (Gops.mul i j) g = Gops.mul (Gops.mul j i) g := by
            calc Gops.mul (Gops.mul i j) g
                = Gops.mul i (Gops.mul j g) := Gops.mul_assoc i j g
              _ = Gops.mul i (Gops.mul g j) := by rw [hgj]
              _ = Gops.mul (Gops.mul i g) j := (Gops.mul_assoc i g j).symm
              _ = Gops.mul j (Gops.mul i g) := h1
              _ = Gops.mul (Gops.mul j i) g := (Gops.mul_assoc j i g).symm
          exact hij (mul_right_cancel Gops h2)
      · right; left
        exact hStepD g j hgi (fun h => hgj h.symm)
    · by_cases hgj : Gops.mul j g = Gops.mul g j
      · right; right; left
        exact hStepD_gen j i g i (fun h => hij h.symm) hgj (fun h => hgi h.symm)
      · right; right; right
        have hgi_law := (hStepC i g hgi).2.2.2
        have hgj_law := (hStepC j g hgj).2.2.2
        have hkg : Gops.mul k g = Gops.mul g k := by
          have hjg' : Gops.mul j g = Gops.mul (Gops.mul g j) c := by
            have h1 := congrArg (fun x => Gops.mul x c) hgj_law
            rw [hj2, Gops.mul_assoc (Gops.mul j g) c c, hc2, Gops.mul_one] at h1
            exact h1.symm
          have hig' : Gops.mul i g = Gops.mul (Gops.mul g i) c := by
            have h1 := congrArg (fun x => Gops.mul x c) hgi_law
            rw [Gops.mul_assoc (Gops.mul i g) c c, hc2, Gops.mul_one] at h1
            exact h1.symm
          calc Gops.mul (Gops.mul i j) g
              = Gops.mul i (Gops.mul j g) := Gops.mul_assoc i j g
            _ = Gops.mul i (Gops.mul (Gops.mul g j) c) := by rw [hjg']
            _ = Gops.mul (Gops.mul (Gops.mul i g) j) c := by rw [← Gops.mul_assoc i (Gops.mul g j) c, ← Gops.mul_assoc i g j]
            _ = Gops.mul (Gops.mul (Gops.mul (Gops.mul g i) c) j) c := by rw [hig']
            _ = Gops.mul (Gops.mul (Gops.mul g i) j) (Gops.mul c c) := by
                rw [Gops.mul_assoc (Gops.mul g i) c j, hc_cent j, ← Gops.mul_assoc (Gops.mul g i) j c, Gops.mul_assoc]
            _ = Gops.mul g (Gops.mul i j) := by rw [hc2, Gops.mul_one, Gops.mul_assoc]
        exact hStepD_gen k i g i (fun h => hk_ne_i h.symm) hkg (fun h => hgi h.symm)
  have hComplInv : ∀ (m : Nat) (hm : m ≤ n),
      let Em := buildCenterComplement Gops c m hm
      Em Gops.one = true ∧
      Em c = false ∧
      (∀ e, Em e = true → IsCentral Gops e ∧ Gops.mul e e = Gops.one) ∧
      (∀ e1 e2, Em e1 = true → Em e2 = true → Em (Gops.mul e1 e2) = true) ∧
      (∀ (idx : Nat) (hidx : idx < m),
        IsCentral Gops ⟨idx, Nat.lt_of_lt_of_le hidx hm⟩ →
        Em ⟨idx, Nat.lt_of_lt_of_le hidx hm⟩ = true ∨
        Em (Gops.mul ⟨idx, Nat.lt_of_lt_of_le hidx hm⟩ c) = true) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨beq_self_eq_true _, beq_false_of_ne hc_ne1, ?_, ?_, ?_⟩
      · intro e he
        have he1 : e = Gops.one := eq_of_beq he
        subst he1
        exact ⟨fun g => by rw [Gops.one_mul, Gops.mul_one], Gops.one_mul Gops.one⟩
      · intro e1 e2 he1 he2
        have h1 : e1 = Gops.one := eq_of_beq he1
        have h2 : e2 = Gops.one := eq_of_beq he2
        subst h1; subst h2; rw [Gops.one_mul]; exact beq_self_eq_true _
      · intro idx hidx; omega
    | succ r ih =>
      intro hr
      obtain ⟨h1, hnc, hcent, hmul, hcov⟩ := ih (Nat.le_of_succ_le hr)
      let Er := buildCenterComplement Gops c r (Nat.le_of_succ_le hr)
      let t : Fin n := ⟨r, hr⟩
      let isCent := allFin (fun g => Gops.mul t g == Gops.mul g t)
      have hisCent_iff : isCent = true ↔ IsCentral Gops t := by
        simp only [isCent, allFin_iff, IsCentral]
        constructor
        · intro h g; exact eq_of_beq (h g)
        · intro h g; rw [h g]; exact beq_self_eq_true _
      by_cases hcond : (isCent && !(Er t) && !(Er (Gops.mul t c))) = true
      · have hEm : buildCenterComplement Gops c (r + 1) hr = fun z => Er z || Er (Gops.mul t z) := by
          dsimp only [buildCenterComplement]; split
          · rfl
          · contradiction
        rw [hEm]
        have h1' : Er Gops.one = true := h1
        have hnc' : Er c = false := hnc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
        obtain ⟨⟨htc_b, hnot_t⟩, hnot_tc⟩ := hcond
        have ht_cent : IsCentral Gops t := hisCent_iff.mp htc_b
        have ht2 : Gops.mul t t = Gops.one := hStepB i j t hij ht_cent
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · show (Er Gops.one || Er (Gops.mul t Gops.one)) = true
          rw [h1']; rfl
        · show (Er c || Er (Gops.mul t c)) = false
          rw [hnc', hnot_tc]; rfl
        · intro e he
          simp only [Bool.or_eq_true] at he
          rcases he with he1 | he2
          · exact hcent e he1
          · obtain ⟨htec, hte2⟩ := hcent (Gops.mul t e) he2
            have he_eq : e = Gops.mul t (Gops.mul t e) := by
              rw [← Gops.mul_assoc, ht2, Gops.one_mul]
            rw [he_eq]
            refine ⟨?_, ?_⟩
            · intro g
              rw [Gops.mul_assoc, htec g, ← Gops.mul_assoc, ht_cent g, Gops.mul_assoc]
            · calc Gops.mul (Gops.mul t (Gops.mul t e)) (Gops.mul t (Gops.mul t e))
                  = Gops.mul (Gops.mul t t) (Gops.mul (Gops.mul t e) (Gops.mul t e)) := by
                      rw [Gops.mul_assoc t, ← Gops.mul_assoc (Gops.mul t e) t, htec t,
                          Gops.mul_assoc t (Gops.mul t e), ← Gops.mul_assoc t t]
                _ = Gops.one := by rw [ht2, hte2, Gops.one_mul]
        · intro e1 e2 he1 he2
          simp only [Bool.or_eq_true] at he1 he2 ⊢
          rcases he1 with h1a | h1b <;> rcases he2 with h2a | h2b
          · exact Or.inl (hmul e1 e2 h1a h2a)
          · right
            have h1c := (hcent e1 h1a).1
            have heq : Gops.mul t (Gops.mul e1 e2) = Gops.mul e1 (Gops.mul t e2) := by
              rw [← Gops.mul_assoc, ← h1c t, Gops.mul_assoc]
            rw [heq]; exact hmul e1 (Gops.mul t e2) h1a h2b
          · right
            rw [← Gops.mul_assoc]
            exact hmul (Gops.mul t e1) e2 h1b h2a
          · left
            have h1c := (hcent (Gops.mul t e1) h1b).1
            have heq : Gops.mul e1 e2 = Gops.mul (Gops.mul t e1) (Gops.mul t e2) := by
              calc Gops.mul e1 e2
                  = Gops.mul (Gops.mul t t) (Gops.mul e1 e2) := by rw [ht2, Gops.one_mul]
                _ = Gops.mul t (Gops.mul (Gops.mul t e1) e2) := by rw [Gops.mul_assoc, Gops.mul_assoc]
                _ = Gops.mul (Gops.mul t e1) (Gops.mul t e2) := by
                    rw [← Gops.mul_assoc, ← h1c t, Gops.mul_assoc]
            rw [heq]; exact hmul _ _ h1b h2b
        · intro idx hidx hicent
          by_cases hir : idx = r
          · subst hir
            left; show (Er t || Er (Gops.mul t t)) = true; rw [ht2, h1']; simp
          · rcases hcov idx (by omega) hicent with hc1 | hc2
            · left; show (Er ⟨idx, _⟩ || Er (Gops.mul t ⟨idx, _⟩)) = true
              have hc1' : Er ⟨idx, Nat.lt_of_lt_of_le hidx hr⟩ = true := hc1
              rw [hc1']; rfl
            · right; show (Er (Gops.mul ⟨idx, _⟩ c) || Er (Gops.mul t (Gops.mul ⟨idx, _⟩ c))) = true
              have hc2' : Er (Gops.mul ⟨idx, Nat.lt_of_lt_of_le hidx hr⟩ c) = true := hc2
              rw [hc2']; rfl
      · have hEm : buildCenterComplement Gops c (r + 1) hr = Er := by
          dsimp only [buildCenterComplement]; split
          · contradiction
          · rfl
        rw [hEm]
        refine ⟨h1, hnc, hcent, hmul, ?_⟩
        intro idx hidx hicent
        by_cases hir : idx = r
        · subst hir
          have htc_b : isCent = true := hisCent_iff.mpr hicent
          cases het : Er t
          · cases hetc : Er (Gops.mul t c)
            · exfalso; apply hcond
              show (isCent && !(Er t) && !(Er (Gops.mul t c))) = true
              rw [htc_b, het, hetc]; rfl
            · exact Or.inr rfl
          · exact Or.inl rfl
        · exact hcov idx (by omega) hicent
  obtain ⟨hE1, hEnc, hEcent, hEmul, hEcov⟩ := hComplInv n (Nat.le_refl n)
  let E : Fin n → Bool := buildCenterComplement Gops c n (Nat.le_refl n)
  refine ⟨hStepD, hStepE, hHom, hInj, h4Coset, hE1, hEcent, hEmul, ?_, ?_, ?_⟩
  · intro q1 q2 e1 e2 he1 _
    have h1c := (hEcent e1 he1).1
    rw [hHom]
    calc Gops.mul (Gops.mul (q8Embed Gops i j q1) e1) (Gops.mul (q8Embed Gops i j q2) e2)
        = Gops.mul (q8Embed Gops i j q1) (Gops.mul (Gops.mul e1 (q8Embed Gops i j q2)) e2) := by
            rw [Gops.mul_assoc, ← Gops.mul_assoc e1]
      _ = Gops.mul (q8Embed Gops i j q1) (Gops.mul (Gops.mul (q8Embed Gops i j q2) e1) e2) := by
            rw [h1c (q8Embed Gops i j q2)]
      _ = Gops.mul (Gops.mul (q8Embed Gops i j q1) (q8Embed Gops i j q2)) (Gops.mul e1 e2) := by
            rw [Gops.mul_assoc (q8Embed Gops i j q2), ← Gops.mul_assoc (q8Embed Gops i j q1)]
  · intro q1 q2 e1 e2 he1 he2 heq
    have hinv_hom : ∀ q : Fin 8, q8Embed Gops i j (q8Ops.inv q) = Gops.inv (q8Embed Gops i j q) := by
      intro q; apply inv_unique Gops; rw [← hHom, q8Ops.mul_inv]; rfl
    have he12 := (hEcent e1 he1).2
    have hq_in_E : q8Embed Gops i j (q8Ops.mul (q8Ops.inv q2) q1) = Gops.mul e2 e1 := by
      rw [hHom, hinv_hom]
      have s1 := congrArg (Gops.mul (Gops.inv (q8Embed Gops i j q2))) heq
      rw [← Gops.mul_assoc, ← Gops.mul_assoc, Gops.inv_mul, Gops.one_mul] at s1
      have s2 := congrArg (fun x => Gops.mul x e1) s1
      rw [Gops.mul_assoc, he12, Gops.mul_one] at s2
      exact s2
    have he21 : E (Gops.mul e2 e1) = true := hEmul e2 e1 he2 he1
    have hq_e : E (q8Embed Gops i j (q8Ops.mul (q8Ops.inv q2) q1)) = true := by
      rw [hq_in_E]; exact he21
    have hqd_zero : ∀ q : Fin 8, E (q8Embed Gops i j q) = true → q = ⟨0, by decide⟩ := by
      refine fin8_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro _; rfl
      · intro hce; exfalso
        have hce' : buildCenterComplement Gops c n (Nat.le_refl n) c = true := hce
        rw [hEnc] at hce'; cases hce'
      · intro hqe; exfalso; exact hij ((hEcent _ hqe).1 j)
      · intro hqe; exfalso
        have h1 := (hEcent _ hqe).1 j
        dsimp [q8Embed] at h1
        have h2 : Gops.mul (Gops.mul i j) c = Gops.mul (Gops.mul j i) c := by
          calc Gops.mul (Gops.mul i j) c
              = Gops.mul i (Gops.mul c j) := by rw [Gops.mul_assoc, ← hc_cent j]
            _ = Gops.mul (Gops.mul i c) j := (Gops.mul_assoc i c j).symm
            _ = Gops.mul j (Gops.mul i c) := h1
            _ = Gops.mul (Gops.mul j i) c := (Gops.mul_assoc j i c).symm
        exact hij (mul_right_cancel Gops h2)
      · intro hqe; exfalso; exact hij ((hEcent _ hqe).1 i).symm
      · intro hqe; exfalso
        have h1 := (hEcent _ hqe).1 i
        dsimp [q8Embed] at h1
        have h2 : Gops.mul (Gops.mul j i) c = Gops.mul (Gops.mul i j) c := by
          calc Gops.mul (Gops.mul j i) c
              = Gops.mul j (Gops.mul c i) := by rw [Gops.mul_assoc, ← hc_cent i]
            _ = Gops.mul (Gops.mul j c) i := (Gops.mul_assoc j c i).symm
            _ = Gops.mul i (Gops.mul j c) := h1
            _ = Gops.mul (Gops.mul i j) c := (Gops.mul_assoc i j c).symm
        exact hij (mul_right_cancel Gops h2).symm
      · intro hqe; exfalso; exact hk_ne_i ((hEcent _ hqe).1 i).symm
      · intro hqe; exfalso
        have h1 := (hEcent _ hqe).1 i
        dsimp [q8Embed] at h1
        have h2 : Gops.mul (Gops.mul k i) c = Gops.mul (Gops.mul i k) c := by
          calc Gops.mul (Gops.mul k i) c
              = Gops.mul k (Gops.mul c i) := by rw [Gops.mul_assoc, ← hc_cent i]
            _ = Gops.mul (Gops.mul k c) i := (Gops.mul_assoc k c i).symm
            _ = Gops.mul i (Gops.mul k c) := h1
            _ = Gops.mul (Gops.mul i k) c := (Gops.mul_assoc i k c).symm
        exact hk_ne_i (mul_right_cancel Gops h2).symm
    have hqd0 := hqd_zero (q8Ops.mul (q8Ops.inv q2) q1) hq_e
    have hq12 : q1 = q2 := by
      have h1 : q8Ops.mul (q8Ops.inv q2) q1 = q8Ops.mul (q8Ops.inv q2) q2 := by
        rw [hqd0, q8Ops.inv_mul]; rfl
      exact mul_left_cancel q8Ops h1
    subst hq12
    exact ⟨rfl, mul_left_cancel Gops heq⟩
  · intro g
    have hcent_split : ∀ z : Fin n, IsCentral Gops z →
        ∃ (b : Bool) (e : Fin n), E e = true ∧ z = if b then Gops.mul c e else e := by
      intro z hz
      rcases hEcov z.val z.isLt hz with h1 | h2
      · exact ⟨false, z, h1, rfl⟩
      · refine ⟨true, Gops.mul z c, h2, ?_⟩
        show z = Gops.mul c (Gops.mul z c)
        rw [hc_cent (Gops.mul z c), Gops.mul_assoc, hc2, Gops.mul_one]
    have hcancel_sq : ∀ x : Fin n, Gops.mul x x = c →
        g = Gops.mul (Gops.mul x c) (Gops.mul x g) := by
      intro x hx2
      calc g = Gops.mul Gops.one g := (Gops.one_mul g).symm
        _ = Gops.mul (Gops.mul c c) g := by rw [hc2]
        _ = Gops.mul (Gops.mul (Gops.mul x x) c) g := by rw [hx2]
        _ = Gops.mul (Gops.mul x (Gops.mul c x)) g := by rw [Gops.mul_assoc x x c, hc_cent x]
        _ = Gops.mul (Gops.mul (Gops.mul x c) x) g := by rw [← Gops.mul_assoc x c x]
        _ = Gops.mul (Gops.mul x c) (Gops.mul x g) := Gops.mul_assoc _ _ _
    rcases h4Coset g with h0 | h1 | h2 | h3
    · obtain ⟨b, e, he, hze⟩ := hcent_split g h0
      cases b
      · exact ⟨⟨0, by decide⟩, e, he, by change Gops.mul Gops.one e = g; rw [Gops.one_mul]; exact hze.symm⟩
      · exact ⟨⟨1, by decide⟩, e, he, by change Gops.mul c e = g; exact hze.symm⟩
    · obtain ⟨b, e, he, hze⟩ := hcent_split (Gops.mul i g) h1
      have hg := hcancel_sq i rfl
      cases b
      · refine ⟨⟨3, by decide⟩, e, he, ?_⟩
        change Gops.mul (Gops.mul i c) e = g
        have hze' : Gops.mul i g = e := hze
        rw [← hze', ← hg]
      · refine ⟨⟨2, by decide⟩, e, he, ?_⟩
        change Gops.mul i e = g
        have hze' : Gops.mul i g = Gops.mul c e := hze
        rw [hg, hze', Gops.mul_assoc i c, ← Gops.mul_assoc c c e, hc2, Gops.one_mul]
    · obtain ⟨b, e, he, hze⟩ := hcent_split (Gops.mul j g) h2
      have hg := hcancel_sq j hj2
      cases b
      · refine ⟨⟨5, by decide⟩, e, he, ?_⟩
        change Gops.mul (Gops.mul j c) e = g
        have hze' : Gops.mul j g = e := hze
        rw [← hze', ← hg]
      · refine ⟨⟨4, by decide⟩, e, he, ?_⟩
        change Gops.mul j e = g
        have hze' : Gops.mul j g = Gops.mul c e := hze
        rw [hg, hze', Gops.mul_assoc j c, ← Gops.mul_assoc c c e, hc2, Gops.one_mul]
    · obtain ⟨b, e, he, hze⟩ := hcent_split (Gops.mul k g) h3
      have hg := hcancel_sq k hk2
      cases b
      · refine ⟨⟨7, by decide⟩, e, he, ?_⟩
        change Gops.mul (Gops.mul k c) e = g
        have hze' : Gops.mul k g = e := hze
        rw [← hze', ← hg]
      · refine ⟨⟨6, by decide⟩, e, he, ?_⟩
        change Gops.mul k e = g
        have hze' : Gops.mul k g = Gops.mul c e := hze
        rw [hg, hze', Gops.mul_assoc k c, ← Gops.mul_assoc c c e, hc2, Gops.one_mul]
