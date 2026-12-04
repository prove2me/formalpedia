-- Prove2me | solution 1 for PrivLittlestone.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T05:09:51.88517+00:00
-- url     : https://prove2.me/submissions/1c7c4c24-bcbc-4e66-8b67-3a489c75fa28

import Mathlib
import Definitions.hex_fe.hex_af.Def_PrivLittlestone_gibbsProb
import Definitions.hex_70.hex_70.Def_PrivLittlestone_AtMostOneDelIns

namespace PL23Aux

open PrivLittlestone

open Classical in
theorem newMass {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η a : ℝ) (hη : 0 < η) (S1 S2 : List Z) (hN : IsInsDelNeighbor S1 S2) :
    (∑ g ∈ sys.C S1 \ sys.C S2, weight sys η a S1 g) ≤
        (Real.exp η * ∑ j ∈ Finset.Icc 1 D, B ^ j * Real.exp (-a * (j : ℝ))) * potential sys η a S2 := by
  have wpos : ∀ (T : List Z) (h : U), 0 ≤ weight sys η a T h := fun T h => (Real.exp_pos _).le
  have hB1 := sys.one_le_B
  have hx0 : 0 < B * Real.exp (-a) := mul_pos (by linarith) (Real.exp_pos _)
  have key : ∀ g ∈ sys.C S1, g ∉ sys.C S2 →
      weight sys η a S1 g ≤
        Real.exp η * Real.exp (-a * ((sys.ρ (sys.F S1 S2 g) - sys.ρ g : ℕ) : ℝ)) *
          weight sys η a S2 (sys.F S1 S2 g) := by
    intro g hg hgn
    have hl : |((cumLoss sys S1 g : ℕ) : ℝ) -
        ((cumLoss sys S2 (sys.F S1 S2 g) : ℕ) : ℝ)| ≤ 1 := sys.F_loss _ _ hN g hg
    have hr := sys.F_rank _ _ hN g hg hgn
    unfold weight
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hr.le]
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hη.le
    linarith
  have P1 : (∑ g ∈ sys.C S1 \ sys.C S2, weight sys η a S1 g) ≤
      (Real.exp η * ∑ j ∈ Finset.Icc 1 D, B ^ j * Real.exp (-a * (j : ℝ))) * potential sys η a S2 := by
    have hmaps : ∀ g ∈ sys.C S1 \ sys.C S2,
        ((sys.F S1 S2 g, sys.ρ (sys.F S1 S2 g) - sys.ρ g) : U × ℕ) ∈
          sys.C S2 ×ˢ Finset.Icc 1 D := by
      intro g hg
      rw [Finset.mem_sdiff] at hg
      have hr := sys.F_rank _ _ hN g hg.1 hg.2
      have hD := sys.ρ_le (sys.F S1 S2 g)
      rw [Finset.mem_product, Finset.mem_Icc]
      exact ⟨sys.F_mem _ _ hN g hg.1, by omega, by omega⟩
    calc (∑ g ∈ sys.C S1 \ sys.C S2, weight sys η a S1 g)
        ≤ ∑ g ∈ sys.C S1 \ sys.C S2,
            (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S2 p.1)
              (sys.F S1 S2 g, sys.ρ (sys.F S1 S2 g) - sys.ρ g) := by
          apply Finset.sum_le_sum
          intro g hg
          rw [Finset.mem_sdiff] at hg
          exact key g hg.1 hg.2
      _ = ∑ p ∈ sys.C S2 ×ˢ Finset.Icc 1 D,
            ∑ g ∈ (sys.C S1 \ sys.C S2).filter (fun g =>
              ((sys.F S1 S2 g, sys.ρ (sys.F S1 S2 g) - sys.ρ g) : U × ℕ) = p),
            (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S2 p.1)
              (sys.F S1 S2 g, sys.ρ (sys.F S1 S2 g) - sys.ρ g) :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ p ∈ sys.C S2 ×ˢ Finset.Icc 1 D,
            B ^ p.2 * (Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S2 p.1) := by
          apply Finset.sum_le_sum
          rintro ⟨h, j⟩ hp
          rw [Finset.mem_product, Finset.mem_Icc] at hp
          have e1 : ∀ g ∈ (sys.C S1 \ sys.C S2).filter (fun g =>
              ((sys.F S1 S2 g, sys.ρ (sys.F S1 S2 g) - sys.ρ g) : U × ℕ) = (h, j)),
              (fun p : U × ℕ => Real.exp η * Real.exp (-a * (p.2 : ℝ)) * weight sys η a S2 p.1)
                (sys.F S1 S2 g, sys.ρ (sys.F S1 S2 g) - sys.ρ g) =
              Real.exp η * Real.exp (-a * (j : ℝ)) * weight sys η a S2 h := by
            intro g hg
            rw [(Finset.mem_filter.mp hg).2]
          rw [Finset.sum_congr rfl e1, Finset.sum_const, nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (wpos _ _))
          refine le_trans ?_ (sys.F_fiber _ _ hN h hp.1 j hp.2.1)
          have hsub : (sys.C S1 \ sys.C S2).filter (fun g =>
              ((sys.F S1 S2 g, sys.ρ (sys.F S1 S2 g) - sys.ρ g) : U × ℕ) = (h, j)) ⊆
              (sys.C S1).filter
                (fun g => sys.F S1 S2 g = h ∧ sys.ρ h - sys.ρ g = j) := by
            intro g hg
            rw [Finset.mem_filter, Finset.mem_sdiff, Prod.mk.injEq] at hg
            rw [Finset.mem_filter]
            obtain ⟨⟨hg1, _⟩, hF, hj⟩ := hg
            subst hF
            exact ⟨hg1, rfl, hj⟩
          exact_mod_cast Finset.card_le_card hsub
      _ = (Real.exp η * ∑ j ∈ Finset.Icc 1 D, B ^ j * Real.exp (-a * (j : ℝ))) * potential sys η a S2 := by
          unfold potential
          rw [Finset.sum_product, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h _
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
  exact P1

theorem common {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η a : ℝ) (hη : 0 < η) (S1 S2 : List Z) (hN : IsInsDelNeighbor S1 S2) (h : U)
    (h1 : h ∈ sys.C S1) (h2 : h ∈ sys.C S2) :
    weight sys η a S1 h ≤ Real.exp η * weight sys η a S2 h := by
  have hl : |((cumLoss sys S1 h : ℕ) : ℝ) - ((cumLoss sys S2 (sys.F S1 S2 h) : ℕ) : ℝ)| ≤ 1 :=
    sys.F_loss _ _ hN h h1
  rw [sys.F_common _ _ hN h h1 h2] at hl
  unfold weight
  rw [← Real.exp_add, Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hη.le
  linarith

theorem gammaBound (η a B τ : ℝ) (D : ℕ) (hη : 0 < η) (hB : 1 ≤ B) (hτ : 0 < τ) (hτ1 : τ < 1)
    (ha : a = η + Real.log (8 * B / τ)) : (Real.exp η * ∑ j ∈ Finset.Icc 1 D, B ^ j * Real.exp (-a * (j : ℝ))) ≤ τ / 7 := by
  have hB0 : 0 < B := by linarith
  have hea : Real.exp (-a) = Real.exp (-η) * (τ / (8 * B)) := by
    rw [ha, neg_add, Real.exp_add, Real.exp_neg (Real.log (8 * B / τ)),
      Real.exp_log (by positivity), inv_div]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = B * Real.exp (-a) := ⟨_, rfl⟩
  have hx8 : x = Real.exp (-η) * τ / 8 := by
    rw [hx, hea]
    field_simp
  have he1 : Real.exp (-η) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  have hep : 0 < Real.exp (-η) := Real.exp_pos _
  have hx0 : 0 < x := by rw [hx8]; positivity
  have hx1 : x ≤ 1 / 8 := by
    rw [hx8]
    have := mul_le_one₀ he1 hτ.le hτ1.le
    linarith
  have hgeo : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, x ^ j = (x - x ^ (n + 1)) / (1 - x) := by
    have hne : (1 : ℝ) - x ≠ 0 := by linarith
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      field_simp
      ring
  have hsum : ∑ j ∈ Finset.Icc 1 D, B ^ j * Real.exp (-a * (j : ℝ)) =
      ∑ j ∈ Finset.Icc 1 D, x ^ j := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hx, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hsum, hgeo]
  have h1 : (x - x ^ (D + 1)) / (1 - x) ≤ x / (1 - x) :=
    div_le_div_of_nonneg_right (by linarith [pow_pos hx0 (D + 1)]) (by linarith)
  have hee : Real.exp η * Real.exp (-η) = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 : Real.exp η * x = τ / 8 := by
    rw [hx8]
    calc Real.exp η * (Real.exp (-η) * τ / 8) = (Real.exp η * Real.exp (-η)) * τ / 8 := by ring
      _ = τ / 8 := by rw [hee, one_mul]
  have h3 : Real.exp η * (x / (1 - x)) = (τ / 8) / (1 - x) := by
    rw [← h2]
    ring
  have h4 : (τ / 8) / (1 - x) ≤ τ / 7 := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hx1 hτ.le
    linarith
  calc Real.exp η * ((x - x ^ (D + 1)) / (1 - x)) ≤ Real.exp η * (x / (1 - x)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (τ / 8) / (1 - x) := h3
    _ ≤ τ / 7 := h4

theorem step {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η τ a : ℝ) (hη : 0 < η) (hη1 : η ≤ 1 / 2) (hτ : 0 < τ) (hτ1 : τ < 1)
    (ha : a = η + Real.log (8 * B / τ)) (S S' : List Z) (hN : IsInsDelNeighbor S S')
    (E : Set U) :
    gibbsProb sys η a S E ≤ Real.exp (2 * η) * gibbsProb sys η a S' E + τ := by
  classical
  obtain ⟨γ, hγe⟩ : ∃ γ : ℝ, (Real.exp η * ∑ j ∈ Finset.Icc 1 D, B ^ j * Real.exp (-a * (j : ℝ))) = γ := ⟨_, rfl⟩
  have hB1 := sys.one_le_B
  have hγ7 : γ ≤ τ / 7 := by
    rw [← hγe]
    exact gammaBound η a B τ D hη hB1 hτ hτ1 ha
  have hγ0 : 0 ≤ γ := by
    rw [← hγe]
    exact mul_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg (by linarith) _) (Real.exp_pos _).le)
  have wpos : ∀ (T : List Z) (h : U), 0 ≤ weight sys η a T h := fun T h => (Real.exp_pos _).le
  have Zpos : ∀ T : List Z, 0 < potential sys η a T := fun T =>
    Finset.sum_pos (fun h _ => Real.exp_pos _) (sys.C_nonempty T)
  have hZ := Zpos S
  have hZ' := Zpos S'
  have hN' : IsInsDelNeighbor S' S := Or.symm hN
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.exp η := ⟨_, rfl⟩
  have he1 : 1 ≤ e := by rw [he]; exact Real.one_le_exp hη.le
  have he3 : e ≤ 2.72 := by
    have h1 : Real.exp η ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
    have h2 := Real.exp_one_lt_d9
    rw [he]
    linarith
  have h2e : Real.exp (2 * η) = e * e := by
    rw [he, ← Real.exp_add]
    congr 1
    ring
  have gin : ∀ (T : List Z) (h : U), h ∈ sys.C T →
      gibbs sys η a T h = weight sys η a T h / potential sys η a T :=
    fun T h hh => by rw [gibbs, if_pos hh]
  have hg0 : ∀ (T : List Z) (h : U), 0 ≤ gibbs sys η a T h := by
    intro T h
    unfold gibbs
    split_ifs
    · exact div_nonneg (wpos _ _) (Zpos T).le
    · exact le_refl _
  have hZZ : potential sys η a S' ≤ (e + γ) * potential sys η a S := by
    have n1 := newMass sys η a hη S' S hN'
    rw [hγe] at n1
    have hsplit := Finset.sum_filter_add_sum_filter_not (sys.C S') (fun h => h ∈ sys.C S)
      (fun h => weight sys η a S' h)
    have c1 : (∑ h ∈ (sys.C S').filter (fun h => h ∈ sys.C S), weight sys η a S' h) ≤
        e * potential sys η a S := by
      calc (∑ h ∈ (sys.C S').filter (fun h => h ∈ sys.C S), weight sys η a S' h)
          ≤ ∑ h ∈ (sys.C S').filter (fun h => h ∈ sys.C S), e * weight sys η a S h := by
            apply Finset.sum_le_sum
            intro h hh
            rw [he]
            exact common sys η a hη S' S hN' h (Finset.mem_filter.mp hh).1
              (Finset.mem_filter.mp hh).2
        _ = e * ∑ h ∈ (sys.C S').filter (fun h => h ∈ sys.C S), weight sys η a S h :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ e * potential sys η a S := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun h hh => (Finset.mem_filter.mp hh).2) (fun h _ _ => wpos _ _)
    have c2 : (∑ h ∈ (sys.C S').filter (fun h => ¬ h ∈ sys.C S), weight sys η a S' h) ≤
        ∑ h ∈ sys.C S' \ sys.C S, weight sys η a S' h := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => wpos _ _)
      intro h hh
      rw [Finset.mem_filter] at hh
      exact Finset.mem_sdiff.mpr hh
    have hpot : potential sys η a S' = ∑ h ∈ sys.C S', weight sys η a S' h := rfl
    rw [hpot, ← hsplit]
    linarith
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℝ, Q' = gibbsProb sys η a S' E := ⟨_, rfl⟩
  have hQ'def : Q' = ∑ h ∈ sys.C S', if h ∈ E then gibbs sys η a S' h else 0 := by
    rw [hQ']
    rfl
  have hQ1 : Q' ≤ 1 := by
    rw [hQ'def]
    calc (∑ h ∈ sys.C S', if h ∈ E then gibbs sys η a S' h else 0)
        ≤ ∑ h ∈ sys.C S', gibbs sys η a S' h := by
          apply Finset.sum_le_sum
          intro h _
          split_ifs
          · exact le_refl _
          · exact hg0 _ _
      _ = 1 := by
          rw [Finset.sum_congr rfl (fun h hh => gin S' h hh), ← Finset.sum_div]
          exact div_self hZ'.ne'
  have hQ0 : 0 ≤ Q' := by
    rw [hQ'def]
    apply Finset.sum_nonneg
    intro h _
    split_ifs
    · exact hg0 _ _
    · exact le_refl _
  rw [← hQ']
  have hA : (∑ h ∈ (sys.C S).filter (fun h => h ∈ sys.C S'),
      if h ∈ E then gibbs sys η a S h else 0) ≤ e * (e + γ) * Q' := by
    rw [hQ'def, Finset.mul_sum]
    calc (∑ h ∈ (sys.C S).filter (fun h => h ∈ sys.C S'),
          if h ∈ E then gibbs sys η a S h else 0)
        ≤ ∑ h ∈ (sys.C S).filter (fun h => h ∈ sys.C S'),
            e * (e + γ) * (if h ∈ E then gibbs sys η a S' h else 0) := by
          apply Finset.sum_le_sum
          intro h hh
          obtain ⟨m1, m2⟩ := Finset.mem_filter.mp hh
          split_ifs
          · rw [gin S h m1, gin S' h m2, div_le_iff₀ hZ]
            have cw := common sys η a hη S S' hN h m1 m2
            rw [← he] at cw
            have r : 1 ≤ (e + γ) * potential sys η a S / potential sys η a S' := by
              rw [le_div_iff₀ hZ']
              linarith
            have hnn : 0 ≤ e * weight sys η a S' h := mul_nonneg (by linarith) (wpos _ _)
            calc weight sys η a S h ≤ e * weight sys η a S' h := cw
              _ = e * weight sys η a S' h * 1 := by ring
              _ ≤ e * weight sys η a S' h *
                    ((e + γ) * potential sys η a S / potential sys η a S') :=
                  mul_le_mul_of_nonneg_left r hnn
              _ = e * (e + γ) * (weight sys η a S' h / potential sys η a S') *
                    potential sys η a S := by ring
          · simp
      _ ≤ ∑ h ∈ sys.C S', e * (e + γ) * (if h ∈ E then gibbs sys η a S' h else 0) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (fun h hh => (Finset.mem_filter.mp hh).2)
          intro h _ _
          apply mul_nonneg (mul_nonneg (by linarith) (by linarith))
          split_ifs
          · exact hg0 _ _
          · exact le_refl _
  have hB : (∑ h ∈ (sys.C S).filter (fun h => ¬ h ∈ sys.C S'),
      if h ∈ E then gibbs sys η a S h else 0) ≤ γ * (e + γ) := by
    have n2 := newMass sys η a hη S S' hN
    rw [hγe] at n2
    calc (∑ h ∈ (sys.C S).filter (fun h => ¬ h ∈ sys.C S'),
          if h ∈ E then gibbs sys η a S h else 0)
        ≤ ∑ h ∈ (sys.C S).filter (fun h => ¬ h ∈ sys.C S'),
            weight sys η a S h / potential sys η a S := by
          apply Finset.sum_le_sum
          intro h hh
          split_ifs
          · rw [gin S h (Finset.mem_filter.mp hh).1]
          · exact div_nonneg (wpos _ _) hZ.le
      _ = (∑ h ∈ (sys.C S).filter (fun h => ¬ h ∈ sys.C S'), weight sys η a S h) /
            potential sys η a S := (Finset.sum_div _ _ _).symm
      _ ≤ (γ * potential sys η a S') / potential sys η a S := by
          apply div_le_div_of_nonneg_right _ hZ.le
          refine le_trans ?_ n2
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun h _ _ => wpos _ _)
          intro h hh
          rw [Finset.mem_filter] at hh
          exact Finset.mem_sdiff.mpr hh
      _ ≤ γ * (e + γ) := by
          rw [div_le_iff₀ hZ]
          have := mul_le_mul_of_nonneg_left hZZ hγ0
          linarith
  unfold gibbsProb
  rw [← Finset.sum_filter_add_sum_filter_not (sys.C S) (fun h => h ∈ sys.C S'), h2e]
  have t1 : e * γ * Q' ≤ e * γ := mul_le_of_le_one_right (mul_nonneg (by linarith) hγ0) hQ1
  have t2 : e * γ ≤ 2.72 * γ := mul_le_mul_of_nonneg_right he3 hγ0
  have t3 : γ * γ ≤ 1 / 7 * γ := mul_le_mul_of_nonneg_right (by linarith) hγ0
  linarith

theorem gp_nonneg {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η a : ℝ) (S : List Z) (E : Set U) : 0 ≤ gibbsProb sys η a S E := by
  unfold gibbsProb
  apply Finset.sum_nonneg
  intro h _
  split_ifs
  · unfold gibbs
    split_ifs
    all_goals first
      | exact le_refl _
      | exact div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun h _ => (Real.exp_pos _).le)
  · exact le_refl _

end PL23Aux

open PrivLittlestone

theorem solution {Z U : Type*} {D : ℕ} {B : ℝ} (sys : RankedCandidateSystem Z U D B)
    (η τ a : ℝ) (hη : 0 < 2 * η) (hη1 : 2 * η ≤ 1) (hτ : 0 < τ) (hτ1 : τ < 1)
    (ha : a = η + Real.log (8 * B / τ)) :
    (∀ S S' : List Z, IsInsDelNeighbor S S' → ∀ E : Set U,
      gibbsProb sys η a S E ≤ Real.exp (2 * η) * gibbsProb sys η a S' E + τ) ∧
    (∀ S S'' : List Z, AtMostOneDelIns S S'' → ∀ E : Set U,
      gibbsProb sys η a S E ≤
        Real.exp (4 * η) * gibbsProb sys η a S'' E + (1 + Real.exp (2 * η)) * τ) := by
  have hη0 : 0 < η := by linarith
  have hη12 : η ≤ 1 / 2 := by linarith
  have st := fun (S S' : List Z) (hN : IsInsDelNeighbor S S') (E : Set U) =>
    PL23Aux.step sys η τ a hη0 hη12 hτ hτ1 ha S S' hN E
  have h1e : 1 ≤ Real.exp (2 * η) := Real.one_le_exp hη.le
  have triv : ∀ (S : List Z) (E : Set U),
      gibbsProb sys η a S E ≤ Real.exp (2 * η) * gibbsProb sys η a S E + τ := by
    intro S E
    have h0 := PL23Aux.gp_nonneg sys η a S E
    have := mul_le_mul_of_nonneg_right h1e h0
    linarith
  refine ⟨st, ?_⟩
  rintro S S'' ⟨S₁, h1, h2⟩ E
  have s1 : gibbsProb sys η a S E ≤ Real.exp (2 * η) * gibbsProb sys η a S₁ E + τ := by
    rcases h1 with h1 | ⟨l, r, u, hS, hS1⟩
    · rw [h1]; exact triv S E
    · exact st S S₁ (Or.inr ⟨l, r, u, hS1, hS⟩) E
  have s2 : gibbsProb sys η a S₁ E ≤ Real.exp (2 * η) * gibbsProb sys η a S'' E + τ := by
    rcases h2 with h2 | ⟨l, r, u, hS1, hS''⟩
    · rw [h2]; exact triv S₁ E
    · exact st S₁ S'' (Or.inl ⟨l, r, u, hS1, hS''⟩) E
  have e4 : Real.exp (4 * η) = Real.exp (2 * η) * Real.exp (2 * η) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e4]
  have := mul_le_mul_of_nonneg_left s2 (Real.exp_pos (2 * η)).le
  linarith
