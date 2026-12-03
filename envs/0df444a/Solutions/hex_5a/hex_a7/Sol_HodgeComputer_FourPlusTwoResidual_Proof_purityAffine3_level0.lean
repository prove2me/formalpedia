-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_level0
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:38:48.773928+00:00
-- url     : https://prove2.me/submissions/6d0be47b-e74a-47ac-a8c6-7c976da98e2f

import Definitions.hex_5a.hex_74.Def_HodgeComputerFPT_PurityAffine3_BaseAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section Level0Proof

variable {K : Type u} [Field K] [CharZero K]

private lemma specSupportVanishes_etale3_level0_aux
    {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀) :
    have _ : (Ideal.span {a₀}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha₀_irr
    let _ : Field (Poly1 K ⧸ Ideal.span {a₀}) := Ideal.Quotient.field (Ideal.span {a₀})
    let π₁ : Poly1 K →+* (Poly1 K ⧸ Ideal.span {a₀}) := Ideal.Quotient.mk (Ideal.span {a₀})
    ∀ (d : ℕ) {R : Type u} [CommRing R] [Algebra K R] (E : EtalePoly3Data K R)
      (b : Poly2 K) (q : Polynomial (Poly1 K ⧸ Ideal.span {a₀})),
      b.Monic → q.Monic → IsCoprime q q.derivative → b.map π₁ = q → q.natDegree = d →
      ∀ {m : ℕ} (fs : Fin m → Poly3 K),
      SpecSupportVanishes K R
        (Fin.cons (E.φ (Polynomial.C (Polynomial.C a₀)))
          (Fin.cons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) 4 := by
  classical
  dsimp only
  have : (Ideal.span {a₀}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha₀_irr
  let _ : Field (Poly1 K ⧸ Ideal.span {a₀}) := Ideal.Quotient.field (Ideal.span {a₀})
  let K₁ := Poly1 K ⧸ Ideal.span {a₀}
  let π₁ : Poly1 K →+* K₁ := Ideal.Quotient.mk (Ideal.span {a₀})
  have : CharZero K₁ := charZero_of_ringHom (π₁.comp Polynomial.C)
  have hcop_a₀ : IsCoprime a₀ a₀.derivative := irreducible_isCoprime_derivative ha₀_irr
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro R _ _ E b q hb_mon hq_mon hq_cop hbq hdeg m fs
    rcases monic_separable_split hq_mon hq_cop with hdeg0 | hq_irr |
      ⟨q₁, q₂, hq₁_mon, hq₂_mon, hprod, hlt₁, hlt₂, hcop₁₂, hcop₁, hcop₂⟩
    · -- Case 1: `q.natDegree = 0`, so `q = 1`, empty zero locus.
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hdeg0
      have h1b : (1 - b).map π₁ = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_one, hbq, hq1, sub_self]
      have h1mem_b : 1 - b ∈ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
        (mem_ideal_map_C_iff_map_eq_zero (Ideal.span {a₀}) (1 - b)).mpr h1b
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at h1mem_b
      obtain ⟨w, hw⟩ := h1mem_b
      have h1eq : E.φ (Polynomial.C w) * E.φ (Polynomial.C (Polynomial.C a₀)) +
          E.φ (Polynomial.C b) = 1 := by
        rw [← map_mul, ← map_add, ← Polynomial.C_mul, ← Polynomial.C_add, mul_comm w, ← hw]
        simp
      refine SpecSupportVanishes.of_one_mem ?_
      rw [← h1eq]
      refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) ?_
      · exact Ideal.subset_span ⟨0, rfl⟩
      · exact Ideal.subset_span ⟨1, rfl⟩
    · -- Case 2: `Irreducible q`, so `K₂ = K₁[X] ⧸ (q)` is a char-0 field.
      have : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irr
      let _ : Field (K₁[X] ⧸ Ideal.span {q}) := Ideal.Quotient.field (Ideal.span {q})
      let K₂ := K₁[X] ⧸ Ideal.span {q}
      let qK₂ : K₁[X] →+* K₂ := Ideal.Quotient.mk (Ideal.span {q})
      let π₂ : Poly2 K →+* K₂ := qK₂.comp (Polynomial.mapRingHom π₁)
      have : CharZero K₂ := charZero_of_ringHom (qK₂.comp Polynomial.C)
      have hπ₂_surj : Function.Surjective π₂ :=
        Ideal.Quotient.mk_surjective.comp
          (Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective)
      have hker_π₂ : RingHom.ker π₂ = Ideal.span {b} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀}) := by
        ext p
        rw [RingHom.mem_ker, mem_span_sup_map_C_iff_dvd]
        change qK₂ (p.map π₁) = 0 ↔ b.map π₁ ∣ p.map π₁
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, hbq]
      have hker_span : RingHom.ker π₂ = Ideal.span {Polynomial.C a₀, b} := by
        rw [hker_π₂, Ideal.map_span, Set.image_singleton, ← Ideal.span_union,
          Set.union_comm, Set.singleton_union]
      have hmap_zero_iff : ∀ g : Poly3 K, g.map π₂ = 0 ↔
          g ∈ Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b} := fun g => by
        have hsp : Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b} =
            Ideal.map Polynomial.C (RingHom.ker π₂) := by
          rw [hker_span, Ideal.map_span, Set.image_pair]
        rw [hsp, mem_ideal_map_C_iff]
        constructor
        · intro h0 n
          rw [RingHom.mem_ker]
          have hn : (g.map π₂).coeff n = 0 := by rw [h0, Polynomial.coeff_zero]
          rwa [Polynomial.coeff_map] at hn
        · intro hn
          ext n
          rw [Polynomial.coeff_map, Polynomial.coeff_zero]
          exact hn n
      have hcop_b_poly2 : (1 : Poly2 K) ∈
          Ideal.span {Polynomial.C a₀, b, b.derivative} := by
        obtain ⟨u, v, huv⟩ := hq_cop
        obtain ⟨U, hU⟩ := Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective u
        obtain ⟨V, hV⟩ := Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective v
        have hsub : (1 - (U * b + V * b.derivative)).map π₁ = 0 := by
          rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_mul, hU, hV, hbq, ← Polynomial.derivative_map, hbq, huv, sub_self]
        have hmem : 1 - (U * b + V * b.derivative) ∈ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
          (mem_ideal_map_C_iff_map_eq_zero (Ideal.span {a₀}) _).mpr hsub
        rw [Ideal.map_span, Set.image_singleton] at hmem
        have h1eq : (1 : Poly2 K) =
            (1 - (U * b + V * b.derivative)) + U * b + V * b.derivative := by ring
        rw [h1eq]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
        · exact Ideal.span_mono (by rintro x rfl; simp) hmem
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      let J : Ideal K₂[X] := Ideal.span (Set.range fun i => (fs i).map π₂)
      obtain ⟨g0, hg0⟩ := IsPrincipalIdealRing.principal J
      by_cases hg0_zero : g0 = 0
      · -- Subcase 2a: all `fs i` vanish mod `(a₀, b)` → smooth codim-2 `![C (C a₀), C b]`.
        have hfs_mem : ∀ i : Fin m,
            fs i ∈ Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b} := fun i => by
          rw [← hmap_zero_iff]
          have hmem : (fs i).map π₂ ∈ Ideal.span ({0} : Set K₂[X]) := by
            rw [← hg0_zero]
            change (fs i).map π₂ ∈ K₂[X] ∙ g0
            rw [← hg0]
            exact Ideal.subset_span ⟨i, rfl⟩
          rwa [Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
        have hzl : ∀ p : PrimeSpectrum R,
            (∀ i : Fin 2, ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)] i ∈ p.asIdeal) ↔
            (∀ j : Fin (m + 2),
              (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
                (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) j ∈ p.asIdeal) := fun p => by
          constructor
          · intro h2 j
            refine Fin.cases (h2 0) (fun j' => Fin.cases (h2 1) (fun i => ?_) j') j
            have hle : Ideal.map E.φ.toRingHom
                (Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b}) ≤ p.asIdeal := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, (rfl | rfl), rfl⟩
              · exact h2 0
              · exact h2 1
            exact hle (Ideal.mem_map_of_mem _ (hfs_mem i))
          · intro hm i
            fin_cases i
            · exact hm 0
            · exact hm 1
        refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
        -- Invert `E.φ (C (C a₀') * C b')` via `of_cover`.
        let d_jac : Poly3 K := Polynomial.C (Polynomial.C a₀.derivative) * Polynomial.C b.derivative
        have hcov : (1 : R) ∈
            Ideal.span (Set.range ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)]) ⊔
              Ideal.span (Set.range ![E.φ d_jac]) := by
          let Ibase : Ideal R :=
            Ideal.span (Set.range ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)])
          have ha'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ (Polynomial.C (Polynomial.C a₀.derivative))} := by
            obtain ⟨u, v, huv⟩ := hcop_a₀
            have h1 : E.φ (Polynomial.C (Polynomial.C u)) * E.φ (Polynomial.C (Polynomial.C a₀)) +
                E.φ (Polynomial.C (Polynomial.C v)) * E.φ (Polynomial.C (Polynomial.C a₀.derivative)) = 1 := by
              have h0 : E.φ (Polynomial.C (Polynomial.C (u * a₀ + v * a₀.derivative))) = 1 := by
                rw [huv, map_one, map_one, map_one]
              simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
            rw [← h1]
            exact Submodule.add_mem_sup
              (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
          have hb'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ (Polynomial.C b.derivative)} := by
            have hmap1 : E.φ (Polynomial.C 1) ∈
                Ideal.map (E.φ.toRingHom.comp Polynomial.C)
                  (Ideal.span {Polynomial.C a₀, b, b.derivative}) :=
              Ideal.mem_map_of_mem _ hcop_b_poly2
            rw [Polynomial.C_1, map_one] at hmap1
            have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
                (Ideal.span {Polynomial.C a₀, b, b.derivative}) ≤
                Ibase ⊔ Ideal.span {E.φ (Polynomial.C b.derivative)} := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, hx, rfl⟩
              rcases hx with rfl | rfl | rfl
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, rfl⟩)
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨1, rfl⟩)
              · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
            exact hle hmap1
          obtain ⟨x₁, hx₁, y₁, hy₁, h1⟩ := Submodule.mem_sup.mp ha'mem
          obtain ⟨x₂, hx₂, y₂, hy₂, h2⟩ := Submodule.mem_sup.mp hb'mem
          rw [Ideal.mem_span_singleton] at hy₁ hy₂
          obtain ⟨r₁, rfl⟩ := hy₁
          obtain ⟨r₂, rfl⟩ := hy₂
          have hprod1 : (x₁ + E.φ (Polynomial.C (Polynomial.C a₀.derivative)) * r₁) *
              (x₂ + E.φ (Polynomial.C b.derivative) * r₂) = 1 := by rw [h1, h2, mul_one]
          rw [← hprod1]
          have hexp : (x₁ + E.φ (Polynomial.C (Polynomial.C a₀.derivative)) * r₁) *
              (x₂ + E.φ (Polynomial.C b.derivative) * r₂) =
              (x₁ * (x₂ + E.φ (Polynomial.C b.derivative) * r₂) +
                (E.φ (Polynomial.C (Polynomial.C a₀.derivative)) * r₁) * x₂) +
              (r₁ * r₂) * E.φ d_jac := by
            dsimp only [d_jac]; rw [map_mul]; ring
          rw [hexp]
          refine Submodule.add_mem_sup
            (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
        refine SpecSupportVanishes.of_cover ![E.φ d_jac] hcov fun j => ?_
        fin_cases j
        change SpecSupportVanishes K (Localization.Away (E.φ d_jac))
          (algebraMap R (Localization.Away (E.φ d_jac)) ∘
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)]) 4
        let E' := E.localization_away (E.φ d_jac)
        have hd_unit : IsUnit (E'.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (E.φ d_jac)
        have hmul_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
            E'.φ (Polynomial.C b.derivative)) := by rwa [← map_mul]
        have ha'_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₀.derivative))) :=
          isUnit_of_mul_isUnit_left hmul_u
        have hb'_u : IsUnit (E'.φ (Polynomial.C b.derivative)) :=
          isUnit_of_mul_isUnit_right hmul_u
        have hfun : (algebraMap R (Localization.Away (E.φ d_jac)) ∘
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b)]) =
            ![E'.φ (Polynomial.C (Polynomial.C a₀)), E'.φ (Polynomial.C b)] := by
          funext i; fin_cases i <;> rfl
        rw [hfun]
        exact E'.vanish_y0_y1 ha₀_mon.ne_zero hb_mon ha'_u hb'_u
      · -- Subcase 2b: `g0 ≠ 0` → monic squarefree lift `H₃`, smooth codim-3 `![C (C a₀), C b, H₃]`.
        obtain ⟨h₃, N₃, hh₃_mon, hh₃_cop, hh₃_dvd, hg0_dvd, _⟩ := exists_sqfreePart g0 hg0_zero
        obtain ⟨H₃, hH₃_mon, hH₃_map⟩ := exists_monic_lift_of_surjective π₂ hπ₂_surj hh₃_mon
        have hfs_mem : ∀ i : Fin m,
            fs i ∈ Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃} := fun i => by
          have hiJ : (fs i).map π₂ ∈ Ideal.span {g0} := by
            change (fs i).map π₂ ∈ K₂[X] ∙ g0
            rw [← hg0]
            exact Ideal.subset_span ⟨i, rfl⟩
          rw [Ideal.mem_span_singleton] at hiJ
          obtain ⟨u0, hu0⟩ := hh₃_dvd.trans hiJ
          obtain ⟨U, hU⟩ := Polynomial.map_surjective π₂ hπ₂_surj u0
          have hsub0 : (fs i - H₃ * U).map π₂ = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_mul, hH₃_map, hU, hu0, sub_self]
          have hsub_mem := (hmap_zero_iff (fs i - H₃ * U)).mp hsub0
          have heq : fs i = (fs i - H₃ * U) + U * H₃ := by ring
          rw [heq]
          refine Ideal.add_mem _ ?_ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          exact Ideal.span_mono (by rintro x (rfl | rfl) <;> simp) hsub_mem
        have hH₃_pow : H₃ ^ N₃ ∈
            Ideal.span (insert (Polynomial.C (Polynomial.C a₀))
              (insert (Polynomial.C b) (Set.range fs))) := by
          have hpowJ : h₃ ^ N₃ ∈ J := by
            rw [hg0, Ideal.mem_span_singleton]
            exact hg0_dvd
          rw [Ideal.mem_span_range_iff_exists_fun] at hpowJ
          obtain ⟨c, hc⟩ := hpowJ
          have hU_ex : ∀ i : Fin m, ∃ U : Poly3 K, U.map π₂ = c i :=
            fun i => Polynomial.map_surjective π₂ hπ₂_surj (c i)
          choose U hU using hU_ex
          have hsub0 : (H₃ ^ N₃ - ∑ i : Fin m, U i * fs i).map π₂ = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_sum, hH₃_map, ← hc]
            rw [sub_eq_zero]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Polynomial.map_mul, hU i]
          have hsub_mem := (hmap_zero_iff _).mp hsub0
          have heq : H₃ ^ N₃ = (H₃ ^ N₃ - ∑ i : Fin m, U i * fs i) + ∑ i : Fin m, U i * fs i := by
            ring
          rw [heq]
          refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun i _ =>
            Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _
              (Set.mem_insert_of_mem _ ⟨i, rfl⟩))))
          exact Ideal.span_mono (by
            rintro x (rfl | rfl)
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hsub_mem
        have hzl : ∀ p : PrimeSpectrum R,
            (∀ i : Fin 3, ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃] i ∈ p.asIdeal) ↔
            (∀ j : Fin (m + 2),
              (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
                (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) j ∈ p.asIdeal) := fun p => by
          constructor
          · intro h3 j
            refine Fin.cases (h3 0) (fun j' => Fin.cases (h3 1) (fun i => ?_) j') j
            have hle : Ideal.map E.φ.toRingHom
                (Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃}) ≤ p.asIdeal := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, hx, rfl⟩
              rcases hx with rfl | rfl | rfl
              · exact h3 0
              · exact h3 1
              · exact h3 2
            exact hle (Ideal.mem_map_of_mem _ (hfs_mem i))
          · intro hm i
            fin_cases i
            · exact hm 0
            · exact hm 1
            · have hle : Ideal.map E.φ.toRingHom
                  (Ideal.span (insert (Polynomial.C (Polynomial.C a₀))
                    (insert (Polynomial.C b) (Set.range fs)))) ≤ p.asIdeal := by
                rw [Ideal.map_span, Ideal.span_le]
                rintro _ ⟨x, hx, rfl⟩
                rcases hx with rfl | rfl | ⟨k, rfl⟩
                · exact hm 0
                · exact hm 1
                · exact hm k.succ.succ
              have hpow_in : (E.φ H₃) ^ N₃ ∈ p.asIdeal := by
                rw [← map_pow]
                exact hle (Ideal.mem_map_of_mem _ hH₃_pow)
              exact p.isPrime.mem_of_pow_mem N₃ hpow_in
        refine SpecSupportVanishes.of_zeroLocus_eq hzl ?_
        -- Invert `E.φ (C (C a₀') * C b' * H₃')` via `of_cover`.
        let d_jac : Poly3 K :=
          Polynomial.C (Polynomial.C a₀.derivative) * Polynomial.C b.derivative * H₃.derivative
        have hcop_H₃ : (1 : Poly3 K) ∈
            Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃, H₃.derivative} := by
          obtain ⟨u, v, huv⟩ := hh₃_cop
          obtain ⟨U, hU⟩ := Polynomial.map_surjective π₂ hπ₂_surj u
          obtain ⟨V, hV⟩ := Polynomial.map_surjective π₂ hπ₂_surj v
          have hsub0 : (1 - (U * H₃ + V * H₃.derivative)).map π₂ = 0 := by
            rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
              Polynomial.map_mul, hU, hV, hH₃_map, ← Polynomial.derivative_map, hH₃_map, huv, sub_self]
          have hsub_mem := (hmap_zero_iff _).mp hsub0
          have heq : (1 : Poly3 K) = (1 - (U * H₃ + V * H₃.derivative)) +
              U * H₃ + V * H₃.derivative := by ring
          rw [heq]
          refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
          · exact Ideal.span_mono (by rintro x (rfl | rfl) <;> simp) hsub_mem
          · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
          · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        have hcov : (1 : R) ∈
            Ideal.span (Set.range
              ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃]) ⊔
            Ideal.span (Set.range ![E.φ d_jac]) := by
          let Ibase : Ideal R := Ideal.span (Set.range
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃])
          have hstep : ∀ (x y : R),
              (1 : R) ∈ Ibase ⊔ Ideal.span {x} → (1 : R) ∈ Ibase ⊔ Ideal.span {y} →
              (1 : R) ∈ Ibase ⊔ Ideal.span {x * y} := fun x y hx hy => by
            obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := Submodule.mem_sup.mp hx
            obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := Submodule.mem_sup.mp hy
            rw [Ideal.mem_span_singleton] at hb₁ hb₂
            obtain ⟨r₁, rfl⟩ := hb₁
            obtain ⟨r₂, rfl⟩ := hb₂
            have hprod1 : (a₁ + x * r₁) * (a₂ + y * r₂) = 1 := by rw [h1, h2, mul_one]
            rw [← hprod1]
            have hexp : (a₁ + x * r₁) * (a₂ + y * r₂) =
                (a₁ * (a₂ + y * r₂) + x * r₁ * a₂) + (r₁ * r₂) * (x * y) := by ring
            rw [hexp]
            exact Submodule.add_mem_sup
              (Ideal.add_mem _ (Ideal.mul_mem_right _ _ ha₁) (Ideal.mul_mem_left _ _ ha₂))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
          have ha'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ (Polynomial.C (Polynomial.C a₀.derivative))} := by
            obtain ⟨u, v, huv⟩ := hcop_a₀
            have h1 : E.φ (Polynomial.C (Polynomial.C u)) * E.φ (Polynomial.C (Polynomial.C a₀)) +
                E.φ (Polynomial.C (Polynomial.C v)) * E.φ (Polynomial.C (Polynomial.C a₀.derivative)) = 1 := by
              have h0 : E.φ (Polynomial.C (Polynomial.C (u * a₀ + v * a₀.derivative))) = 1 := by
                rw [huv, map_one, map_one, map_one]
              simpa only [Polynomial.C_add, Polynomial.C_mul, map_add, map_mul] using h0
            rw [← h1]
            exact Submodule.add_mem_sup
              (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
              (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
          have hb'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ (Polynomial.C b.derivative)} := by
            have hmap1 : E.φ (Polynomial.C 1) ∈
                Ideal.map (E.φ.toRingHom.comp Polynomial.C)
                  (Ideal.span {Polynomial.C a₀, b, b.derivative}) :=
              Ideal.mem_map_of_mem _ hcop_b_poly2
            rw [Polynomial.C_1, map_one] at hmap1
            have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
                (Ideal.span {Polynomial.C a₀, b, b.derivative}) ≤
                Ibase ⊔ Ideal.span {E.φ (Polynomial.C b.derivative)} := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, hx, rfl⟩
              rcases hx with rfl | rfl | rfl
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, rfl⟩)
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨1, rfl⟩)
              · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
            exact hle hmap1
          have hH'mem : (1 : R) ∈ Ibase ⊔ Ideal.span {E.φ H₃.derivative} := by
            have hmap1 : E.φ 1 ∈ Ideal.map E.φ.toRingHom
                (Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃, H₃.derivative}) :=
              Ideal.mem_map_of_mem _ hcop_H₃
            rw [map_one] at hmap1
            have hle : Ideal.map E.φ.toRingHom
                (Ideal.span {Polynomial.C (Polynomial.C a₀), Polynomial.C b, H₃, H₃.derivative}) ≤
                Ibase ⊔ Ideal.span {E.φ H₃.derivative} := by
              rw [Ideal.map_span, Ideal.span_le]
              rintro _ ⟨x, hx, rfl⟩
              rcases hx with rfl | rfl | rfl | rfl
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, rfl⟩)
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨1, rfl⟩)
              · exact Ideal.mem_sup_left (Ideal.subset_span ⟨2, rfl⟩)
              · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
            exact hle hmap1
          have h123 := hstep _ _ (hstep _ _ ha'mem hb'mem) hH'mem
          have hrange : Set.range ![E.φ d_jac] =
              ({E.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
                E.φ (Polynomial.C b.derivative) * E.φ H₃.derivative} : Set R) := by
            ext x; simp [d_jac, map_mul]
          rwa [hrange]
        refine SpecSupportVanishes.of_cover ![E.φ d_jac] hcov fun j => ?_
        fin_cases j
        change SpecSupportVanishes K (Localization.Away (E.φ d_jac))
          (algebraMap R (Localization.Away (E.φ d_jac)) ∘
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃]) 4
        let E' := E.localization_away (E.φ d_jac)
        have hd_unit : IsUnit (E'.φ d_jac) := IsLocalization.Away.algebraMap_isUnit (E.φ d_jac)
        have hmul_u : IsUnit (E'.φ (Polynomial.C (Polynomial.C a₀.derivative)) *
            E'.φ (Polynomial.C b.derivative) * E'.φ H₃.derivative) := by
          simpa [d_jac, map_mul] using hd_unit
        have hab_u := isUnit_of_mul_isUnit_left hmul_u
        have ha'_u := isUnit_of_mul_isUnit_left hab_u
        have hb'_u := isUnit_of_mul_isUnit_right hab_u
        have hH'_u := isUnit_of_mul_isUnit_right hmul_u
        have hfun : (algebraMap R (Localization.Away (E.φ d_jac)) ∘
            ![E.φ (Polynomial.C (Polynomial.C a₀)), E.φ (Polynomial.C b), E.φ H₃]) =
            ![E'.φ (Polynomial.C (Polynomial.C a₀)), E'.φ (Polynomial.C b), E'.φ H₃] := by
          funext i; fin_cases i <;> rfl
        rw [hfun]
        exact E'.vanish_y0_y1_y2 ha₀_mon.ne_zero hb_mon hH₃_mon ha'_u hb'_u hH'_u
    · -- Case 3: `q = q₁ * q₂` coprime strictly smaller → lift and cover by `D(C b₁), D(C b₂)`.
      obtain ⟨b₁, hb₁_mon, hb₁_map⟩ :=
        exists_monic_lift_of_surjective π₁ Ideal.Quotient.mk_surjective hq₁_mon
      obtain ⟨b₂, hb₂_mon, hb₂_map⟩ :=
        exists_monic_lift_of_surjective π₁ Ideal.Quotient.mk_surjective hq₂_mon
      have hsub_prod : (b - b₁ * b₂).map π₁ = 0 := by
        rw [Polynomial.map_sub, Polynomial.map_mul, hbq, hb₁_map, hb₂_map, hprod, sub_self]
      have hsub_mem : b - b₁ * b₂ ∈ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
        (mem_ideal_map_C_iff_map_eq_zero (Ideal.span {a₀}) _).mpr hsub_prod
      rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hsub_mem
      obtain ⟨w, hw⟩ := hsub_mem
      have hcop_lift : (1 : Poly2 K) ∈ Ideal.span {Polynomial.C a₀, b₁, b₂} := by
        obtain ⟨u, v, huv⟩ := hcop₁₂
        obtain ⟨U, hU⟩ := Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective u
        obtain ⟨V, hV⟩ := Polynomial.map_surjective π₁ Ideal.Quotient.mk_surjective v
        have h0 : (1 - (U * b₁ + V * b₂)).map π₁ = 0 := by
          rw [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_add, Polynomial.map_mul,
            Polynomial.map_mul, hU, hV, hb₁_map, hb₂_map, huv, sub_self]
        have hm : 1 - (U * b₁ + V * b₂) ∈ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
          (mem_ideal_map_C_iff_map_eq_zero (Ideal.span {a₀}) _).mpr h0
        rw [Ideal.map_span, Set.image_singleton] at hm
        have heq : (1 : Poly2 K) = (1 - (U * b₁ + V * b₂)) + U * b₁ + V * b₂ := by ring
        rw [heq]
        refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
        · exact Ideal.span_mono (by rintro x rfl; simp) hm
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      have hcov : (1 : R) ∈
          Ideal.span (Set.range (Fin.cons (E.φ (Polynomial.C (Polynomial.C a₀)))
            (Fin.cons (E.φ (Polynomial.C b)) (E.φ ∘ fs)))) ⊔
          Ideal.span (Set.range ![E.φ (Polynomial.C b₁), E.φ (Polynomial.C b₂)]) := by
        have hmap1 : E.φ (Polynomial.C 1) ∈
            Ideal.map (E.φ.toRingHom.comp Polynomial.C) (Ideal.span {Polynomial.C a₀, b₁, b₂}) :=
          Ideal.mem_map_of_mem _ hcop_lift
        rw [Polynomial.C_1, map_one] at hmap1
        have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
            (Ideal.span {Polynomial.C a₀, b₁, b₂}) ≤
            Ideal.span (Set.range (Fin.cons (E.φ (Polynomial.C (Polynomial.C a₀)))
              (Fin.cons (E.φ (Polynomial.C b)) (E.φ ∘ fs)))) ⊔
            Ideal.span (Set.range ![E.φ (Polynomial.C b₁), E.φ (Polynomial.C b₂)]) := by
          rw [Ideal.map_span, Ideal.span_le]
          rintro _ ⟨x, hx, rfl⟩
          rcases hx with rfl | rfl | rfl
          · exact Ideal.mem_sup_left (Ideal.subset_span ⟨0, rfl⟩)
          · exact Ideal.mem_sup_right (Ideal.subset_span ⟨0, rfl⟩)
          · exact Ideal.mem_sup_right (Ideal.subset_span ⟨1, rfl⟩)
        exact hle hmap1
      refine SpecSupportVanishes.of_cover ![E.φ (Polynomial.C b₁), E.φ (Polynomial.C b₂)] hcov
        fun j => ?_
      fin_cases j
      · -- On `D(E.φ (C b₁))`: `b₁` is a unit, so `V(a₀, b, fs) = V(a₀, b₂, fs)`.
        let E' := E.localization_away (E.φ (Polynomial.C b₁))
        have hu1 : IsUnit (E'.φ (Polynomial.C b₁)) :=
          IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C b₁))
        have hb_eq : E'.φ (Polynomial.C b) =
            E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) +
              E'.φ (Polynomial.C (Polynomial.C a₀)) * E'.φ (Polynomial.C w) := by
          have hb2 : b = b₁ * b₂ + Polynomial.C a₀ * w := by
            have := hw; linear_combination this
          rw [hb2, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_mul, map_add, map_mul, map_mul]
        have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C b₁))),
            (∀ k : Fin (m + 2), (finCons (E'.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (E'.φ (Polynomial.C b₂)) (E'.φ ∘ fs))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
            change E'.φ (Polynomial.C b) ∈ p.asIdeal
            rw [hb_eq]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left _ (h 1))
              (p.asIdeal.mul_mem_right _ (h 0))
          · intro h k
            refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
            have hb_in : E'.φ (Polynomial.C b) ∈ p.asIdeal := h 1
            have ha_in : E'.φ (Polynomial.C (Polynomial.C a₀)) ∈ p.asIdeal := h 0
            have hprod_in : E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) ∈ p.asIdeal := by
              have h1 : E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) =
                  E'.φ (Polynomial.C b) - E'.φ (Polynomial.C (Polynomial.C a₀)) * E'.φ (Polynomial.C w) := by
                rw [hb_eq]; ring
              rw [h1]
              exact p.asIdeal.sub_mem hb_in (p.asIdeal.mul_mem_right _ ha_in)
            exact (p.isPrime.mem_or_mem hprod_in).resolve_left fun h1 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 hu1)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl
          (ih q₂.natDegree (hdeg ▸ hlt₂) E' b₂ q₂ hb₂_mon hq₂_mon hcop₂ hb₂_map rfl fs)
      · -- On `D(E.φ (C b₂))`: `b₂` is a unit, so `V(a₀, b, fs) = V(a₀, b₁, fs)`.
        let E' := E.localization_away (E.φ (Polynomial.C b₂))
        have hu2 : IsUnit (E'.φ (Polynomial.C b₂)) :=
          IsLocalization.Away.algebraMap_isUnit (E.φ (Polynomial.C b₂))
        have hb_eq : E'.φ (Polynomial.C b) =
            E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) +
              E'.φ (Polynomial.C (Polynomial.C a₀)) * E'.φ (Polynomial.C w) := by
          have hb2 : b = b₁ * b₂ + Polynomial.C a₀ * w := by
            have := hw; linear_combination this
          rw [hb2, Polynomial.C_add, Polynomial.C_mul, Polynomial.C_mul, map_add, map_mul, map_mul]
        have hzl : ∀ p : PrimeSpectrum (Localization.Away (E.φ (Polynomial.C b₂))),
            (∀ k : Fin (m + 2), (finCons (E'.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (E'.φ (Polynomial.C b₁)) (E'.φ ∘ fs))) k ∈ p.asIdeal) ↔
            (∀ k : Fin (m + 2), (algebraMap R _ ∘ finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
              (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
          constructor
          · intro h k
            refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
            change E'.φ (Polynomial.C b) ∈ p.asIdeal
            rw [hb_eq]
            exact p.asIdeal.add_mem (p.asIdeal.mul_mem_right _ (h 1))
              (p.asIdeal.mul_mem_right _ (h 0))
          · intro h k
            refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
            have hb_in : E'.φ (Polynomial.C b) ∈ p.asIdeal := h 1
            have ha_in : E'.φ (Polynomial.C (Polynomial.C a₀)) ∈ p.asIdeal := h 0
            have hprod_in : E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) ∈ p.asIdeal := by
              have h1 : E'.φ (Polynomial.C b₁) * E'.φ (Polynomial.C b₂) =
                  E'.φ (Polynomial.C b) - E'.φ (Polynomial.C (Polynomial.C a₀)) * E'.φ (Polynomial.C w) := by
                rw [hb_eq]; ring
              rw [h1]
              exact p.asIdeal.sub_mem hb_in (p.asIdeal.mul_mem_right _ ha_in)
            exact (p.isPrime.mem_or_mem hprod_in).resolve_right fun h2 =>
              p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h2 hu2)
        exact SpecSupportVanishes.of_zeroLocus_eq hzl
          (ih q₁.natDegree (hdeg ▸ hlt₁) E' b₁ q₁ hb₁_mon hq₁_mon hcop₁ hb₁_map rfl fs)

/-- **Level 0 (étale 3-variable purity):** `V(C (C a₀), C b₀, fs…)` vanishes below degree 4
whenever `a₀ : Poly1 K` is monic irreducible and `b₀ : Poly2 K` is nonzero modulo `a₀`. -/
theorem specSupportVanishes_etale3_level0 {R : Type u} [CommRing R] [Algebra K R]
    (E : EtalePoly3Data K R) {a₀ : Poly1 K} (ha₀_mon : a₀.Monic) (ha₀_irr : Irreducible a₀)
    {b₀ : Poly2 K} (hb₀ : b₀.map (Ideal.Quotient.mk (Ideal.span {a₀})) ≠ 0)
    {m : ℕ} (fs : Fin m → Poly3 K) :
    SpecSupportVanishes K R
      (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b₀)) (E.φ ∘ fs))) 4 := by
  classical
  have : (Ideal.span {a₀}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible ha₀_irr
  let _ : Field (Poly1 K ⧸ Ideal.span {a₀}) := Ideal.Quotient.field (Ideal.span {a₀})
  let K₁ := Poly1 K ⧸ Ideal.span {a₀}
  let π₁ : Poly1 K →+* K₁ := Ideal.Quotient.mk (Ideal.span {a₀})
  have : CharZero K₁ := charZero_of_ringHom (π₁.comp Polynomial.C)
  obtain ⟨q, N, hq_mon, hq_cop, hq_dvd, hb₀_dvd, _⟩ := exists_sqfreePart (b₀.map π₁) hb₀
  obtain ⟨b, hb_mon, hb_map⟩ := exists_monic_lift_of_surjective π₁ Ideal.Quotient.mk_surjective hq_mon
  have hb₀_in : b₀ ∈ Ideal.span {b} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀}) :=
    (mem_span_sup_map_C_iff_dvd (Ideal.span {a₀}) b b₀).mpr (hb_map.symm ▸ hq_dvd)
  have hbN_in : b ^ N ∈ Ideal.span {b₀} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀}) := by
    rw [mem_span_sup_map_C_iff_dvd, Polynomial.map_pow, hb_map]
    exact hb₀_dvd
  have hzl : ∀ p : PrimeSpectrum R,
      (∀ k : Fin (m + 2), (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b)) (E.φ ∘ fs))) k ∈ p.asIdeal) ↔
      (∀ k : Fin (m + 2), (finCons (E.φ (Polynomial.C (Polynomial.C a₀)))
        (finCons (E.φ (Polynomial.C b₀)) (E.φ ∘ fs))) k ∈ p.asIdeal) := fun p => by
    constructor
    · intro h k
      refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
      have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
          (Ideal.span {b} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀})) ≤ p.asIdeal := by
        rw [Ideal.map_sup, Ideal.map_span, Ideal.map_map, Ideal.map_span, sup_le_iff,
          Ideal.span_le, Ideal.span_le]
        constructor
        · rintro _ ⟨x, rfl, rfl⟩; exact h 1
        · rintro _ ⟨x, rfl, rfl⟩; exact h 0
      exact hle (Ideal.mem_map_of_mem _ hb₀_in)
    · intro h k
      refine Fin.cases (h 0) (fun k' => Fin.cases ?_ (fun i => h i.succ.succ) k') k
      have hle : Ideal.map (E.φ.toRingHom.comp Polynomial.C)
          (Ideal.span {b₀} ⊔ Ideal.map Polynomial.C (Ideal.span {a₀})) ≤ p.asIdeal := by
        rw [Ideal.map_sup, Ideal.map_span, Ideal.map_map, Ideal.map_span, sup_le_iff,
          Ideal.span_le, Ideal.span_le]
        constructor
        · rintro _ ⟨x, rfl, rfl⟩; exact h 1
        · rintro _ ⟨x, rfl, rfl⟩; exact h 0
      have hpow_in : (E.φ (Polynomial.C b)) ^ N ∈ p.asIdeal := by
        rw [← map_pow, ← Polynomial.C_pow]
        exact hle (Ideal.mem_map_of_mem _ hbN_in)
      exact p.isPrime.mem_of_pow_mem N hpow_in
  exact SpecSupportVanishes.of_zeroLocus_eq hzl
    (specSupportVanishes_etale3_level0_aux ha₀_mon ha₀_irr q.natDegree E b q hb_mon hq_mon
      hq_cop hb_map rfl fs)

end Level0Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3Level0Bundle.{u} where
  specSupportVanishes_etale3_level0 := FptCech.specSupportVanishes_etale3_level0
