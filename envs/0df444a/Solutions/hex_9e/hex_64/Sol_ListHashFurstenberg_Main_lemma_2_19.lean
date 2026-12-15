-- Prove2me | solution 1 for ListHashFurstenberg.Main.lemma_2_19
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:30:48.407376+00:00
-- url     : https://prove2.me/submissions/c6dd44cb-205b-4887-ab51-e606d22017a7

import Mathlib
import Definitions.hex_89.hex_a3.Def_ListHashFurstenberg_Main_SurjLaw

open MeasureTheory ListHashFurstenberg.Main

namespace LHF219

variable {F : Type*} [Field F] [Fintype F] {V : Type*} [AddCommGroup V] [Module F V] {d : ℕ}

@[reducible] def topMS (F : Type*) (d : ℕ) : MeasurableSpace (Fin d → F) := ⊤
attribute [local instance] topMS

lemma L_apply (g : Module.Free.ChooseBasisIndex F V → Fin d → F) (v : V) :
    linOfCoords F V d g v = ((Module.Free.chooseBasis F V).repr v).sum (fun i a => a • g i) := by
  unfold linOfCoords; rw [Module.Basis.constr_apply]

lemma L_add (g c : Module.Free.ChooseBasisIndex F V → Fin d → F) :
    linOfCoords F V d (g + c) = linOfCoords F V d g + linOfCoords F V d c := by
  unfold linOfCoords; exact map_add _ _ _

instance uniformVec_prob : IsProbabilityMeasure (uniformVec F d) := by
  unfold uniformVec; exact PMF.toMeasure.isProbabilityMeasure _

lemma uniform_map_add (a : Fin d → F) : (uniformVec F d).map (· + a) = uniformVec F d := by
  classical
  ext s hs
  rw [Measure.map_apply measurable_from_top hs]
  unfold uniformVec
  rw [PMF.toMeasure_uniformOfFintype_apply (s := (fun x => x + a) ⁻¹' s) (by trivial),
    PMF.toMeasure_uniformOfFintype_apply (s := s) (by trivial)]
  congr 2
  exact Fintype.card_congr ((Equiv.addRight a).subtypeEquiv (fun x => Iff.rfl))

lemma linLaw_map_add (c : Module.Free.ChooseBasisIndex F V → Fin d → F) :
    (linLaw F V d).map (fun g i => (· + c i) (g i)) = linLaw F V d := by
  unfold linLaw
  refine (Measure.infinitePi_map_pi (X := fun _ => Fin d → F) _
    (f := fun i (x : Fin d → F) => x + c i) (fun i => measurable_from_top)).trans ?_
  congr 1; funext i; exact uniform_map_add (c i)

def translE (c : Module.Free.ChooseBasisIndex F V → Fin d → F) :
    (Module.Free.ChooseBasisIndex F V → Fin d → F) ≃ᵐ
      (Module.Free.ChooseBasisIndex F V → Fin d → F) where
  toFun g i := g i + c i
  invFun g i := g i - c i
  left_inv g := by funext i; simp
  right_inv g := by funext i; simp
  measurable_toFun := by
    change Measurable (fun g : Module.Free.ChooseBasisIndex F V → Fin d → F => fun i => g i + c i)
    exact measurable_pi_lambda _ (fun i =>
      (measurable_from_top (f := fun x : Fin d → F => x + c i)).comp (measurable_pi_apply i))
  measurable_invFun := by
    change Measurable (fun g : Module.Free.ChooseBasisIndex F V → Fin d → F => fun i => g i - c i)
    exact measurable_pi_lambda _ (fun i =>
      (measurable_from_top (f := fun x : Fin d → F => x - c i)).comp (measurable_pi_apply i))

lemma measure_preimage_transl (c : Module.Free.ChooseBasisIndex F V → Fin d → F)
    (S : Set (Module.Free.ChooseBasisIndex F V → Fin d → F)) :
    linLaw F V d ((translE c) ⁻¹' S) = linLaw F V d S := by
  rw [← MeasurableEquiv.map_apply]
  have : ⇑(translE c) = fun g i => (· + c i) (g i) := rfl
  rw [this, linLaw_map_add c]

lemma measurableSet_Z (z : V) (w : Fin d → F) :
    MeasurableSet {g : Module.Free.ChooseBasisIndex F V → Fin d → F |
      linOfCoords F V d g z = w} := by
  classical
  have : MeasurableSingletonClass (Fin d → F) := ⟨fun _ => trivial⟩
  set s := ((Module.Free.chooseBasis F V).repr z).support
  have : {g : Module.Free.ChooseBasisIndex F V → Fin d → F | linOfCoords F V d g z = w} =
      (Finset.restrict s) ⁻¹' {h : s → Fin d → F |
        ∑ i : s, (Module.Free.chooseBasis F V).repr z i • h i = w} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, L_apply, Finsupp.sum, Finset.restrict]
    rw [Finset.sum_coe_sort s (fun i => (Module.Free.chooseBasis F V).repr z i • g i)]
  rw [this]
  exact Finset.measurable_restrict _ (Set.toFinite _).measurableSet


lemma f_apply (f : V →ₗ[F] (Fin d → F)) (v : V) :
    f v = ((Module.Free.chooseBasis F V).repr v).sum
      (fun i a => a • f (Module.Free.chooseBasis F V i)) := by
  conv_lhs => rw [← (Module.Free.chooseBasis F V).constr_self F f]
  rw [Module.Basis.constr_apply]

lemma linLaw_A_ne_zero (hsurj : ∃ f : V →ₗ[F] (Fin d → F), Function.Surjective f) :
    linLaw F V d {g | Function.Surjective (linOfCoords F V d g)} ≠ 0 := by
  classical
  obtain ⟨f, hf⟩ := hsurj
  set b := Module.Free.chooseBasis F V
  choose v hv using fun j : Fin d => hf (Pi.single j 1)
  set I : Finset (Module.Free.ChooseBasisIndex F V) :=
    Finset.univ.biUnion (fun j => (b.repr (v j)).support)
  have hsub : Set.pi (I : Set _) (fun i => {f (b i)}) ⊆
      {g | Function.Surjective (linOfCoords F V d g)} := by
    intro g hg
    have key : ∀ j, linOfCoords F V d g (v j) = Pi.single j 1 := by
      intro j
      rw [← hv j, L_apply, f_apply]
      apply Finsupp.sum_congr
      intro i hi
      have hiI : i ∈ I := Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hi⟩
      have := hg i hiI
      simp only [Set.mem_singleton_iff] at this
      rw [this]
    intro y
    refine ⟨∑ j, y j • v j, ?_⟩
    simp only [map_sum, map_smul, key]
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono hsub))
  unfold linLaw
  rw [Measure.infinitePi_pi (X := fun _ => Fin d → F) (fun _ => uniformVec F d)
    (fun i _ => by trivial)]
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  unfold uniformVec
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSpace.measurableSet_top,
    PMF.uniformOfFintype_apply]
  simp

lemma key1 {z : V} (hz : z ≠ 0) (w : Fin d → F) :
    linLaw F V d ({g | Function.Surjective (linOfCoords F V d g)} ∩
      {g | linOfCoords F V d g z = 0}) ≤
    linLaw F V d ({g | Function.Surjective (linOfCoords F V d g)} ∩
      {g | linOfCoords F V d g z = w}) := by
  set b := Module.Free.chooseBasis F V
  obtain ⟨i, hi⟩ : ∃ i, b.repr z i ≠ 0 := by
    by_contra h
    push Not at h
    exact hz (b.repr.injective (by ext i; simp [h]))
  set lam : V →ₗ[F] F := (b.repr z i)⁻¹ • b.coord i
  have hlam : lam z = 1 := by simp [lam, hi]
  set φ : V →ₗ[F] (Fin d → F) := lam.smulRight w
  set c : Module.Free.ChooseBasisIndex F V → Fin d → F := fun j => φ (b j)
  have hc : linOfCoords F V d c = φ := by unfold linOfCoords; exact b.constr_self F φ
  refine le_trans ?_ (le_of_eq (measure_preimage_transl c _))
  apply measure_mono
  rintro g ⟨hgs, hgz⟩
  simp only [Set.mem_ofPred_eq] at hgs hgz
  have hL : linOfCoords F V d (translE c g) = linOfCoords F V d g + φ := by
    rw [← hc, ← L_add]; rfl
  show Function.Surjective (linOfCoords F V d (translE c g)) ∧
    linOfCoords F V d (translE c g) z = w
  rw [hL]
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hgs y
    refine ⟨v - lam v • z, ?_⟩
    rw [LinearMap.add_apply, map_sub, map_smul, hgz, hv, map_sub, map_smul]
    simp [φ, hlam]
  · rw [LinearMap.add_apply, hgz]
    simp [φ, hlam]

lemma key2 {z : V} (hz : z ≠ 0) :
    (Fintype.card (Fin d → F) : ENNReal) *
      linLaw F V d ({g | Function.Surjective (linOfCoords F V d g)} ∩
        {g | linOfCoords F V d g z = 0}) ≤
    linLaw F V d {g | Function.Surjective (linOfCoords F V d g)} := by
  set μ := linLaw F V d
  set A := {g | Function.Surjective (linOfCoords F V d g)}
  set A' := toMeasurable μ A
  calc (Fintype.card (Fin d → F) : ENNReal) * μ (A ∩ {g | linOfCoords F V d g z = 0})
      = ∑ _w : Fin d → F, μ (A ∩ {g | linOfCoords F V d g z = 0}) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ w : Fin d → F, μ (A ∩ {g | linOfCoords F V d g z = w}) :=
        Finset.sum_le_sum fun w _ => key1 hz w
    _ ≤ ∑ w : Fin d → F, μ (A' ∩ {g | linOfCoords F V d g z = w}) :=
        Finset.sum_le_sum fun w _ =>
          measure_mono (Set.inter_subset_inter_left _ (subset_toMeasurable _ _))
    _ = μ (⋃ w : Fin d → F, A' ∩ {g | linOfCoords F V d g z = w}) := by
        rw [measure_iUnion, tsum_fintype]
        · intro w w' hww'
          refine Set.disjoint_left.2 ?_
          rintro g ⟨_, hg⟩ ⟨_, hg'⟩
          exact hww' (hg.symm.trans hg')
        · intro w
          exact (measurableSet_toMeasurable _ _).inter (measurableSet_Z z w)
    _ ≤ μ A' := measure_mono (Set.iUnion_subset fun w => Set.inter_subset_left)
    _ = μ A := measure_toMeasurable _


end LHF219

open LHF219 in
open Classical in
theorem solution {F : Type*} [Field F] [Fintype F] (V : Type*) [AddCommGroup V] [Module F V]
    (t : ℕ) (hsurj : ∃ f : V →ₗ[F] (Fin (2 * t) → F), Function.Surjective f)
    (B : Finset V) (hB : B.card ≤ Fintype.card F ^ t) :
    1 / 2 ≤ probSurj F V (2 * t) (fun f => (B.image f).card = B.card) := by
  haveI : IsProbabilityMeasure (linLaw F V (2 * t)) := by unfold linLaw; infer_instance
  set μ := linLaw F V (2 * t) with hμ
  set A := {g | Function.Surjective (linOfCoords F V (2 * t) g)} with hAdef
  set E := {g | Function.Surjective (linOfCoords F V (2 * t) g) ∧
    (B.image (linOfCoords F V (2 * t) g)).card = B.card} with hEdef
  have hA0 : μ A ≠ 0 := linLaw_A_ne_zero hsurj
  have hAfin : μ A ≠ ⊤ := measure_ne_top _ _
  have hEfin : μ E ≠ ⊤ := measure_ne_top _ _
  -- unordered pairs
  set N : Sym2 V → Set _ := Sym2.lift ⟨fun x y => A ∩ {g | linOfCoords F V (2 * t) g x =
      linOfCoords F V (2 * t) g y}, by intro x y; ext g; simp [eq_comm]⟩ with hN
  set U := B.offDiag.image Sym2.mk.uncurry with hU
  have hUcard : U.card = B.card.choose 2 := Sym2.card_image_offDiag B
  set K : ENNReal := (Fintype.card (Fin (2 * t) → F) : ENNReal) with hK
  have hK0 : K ≠ 0 := by simp [hK]
  have hKtop : K ≠ ⊤ := by simp [hK]
  have hsub : A \ E ⊆ ⋃ s ∈ U, N s := by
    rintro g ⟨hgA, hgE⟩
    have hni : ¬ Set.InjOn (linOfCoords F V (2 * t) g) B := by
      intro hinj
      exact hgE ⟨hgA, Finset.card_image_of_injOn hinj⟩
    simp only [Set.InjOn, not_forall] at hni
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hni
    refine Set.mem_biUnion (x := s(x, y)) ?_ ?_
    · exact Finset.mem_image.2 ⟨(x, y), Finset.mem_offDiag.2 ⟨hx, hy, hne⟩, rfl⟩
    · simp only [hN, Sym2.lift_mk]
      exact ⟨hgA, hxy⟩
  have hNs : ∀ s ∈ U, K * μ (N s) ≤ μ A := by
    intro s hs
    obtain ⟨⟨x, y⟩, hp, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.1 hp
    have : N (Sym2.mk.uncurry (x, y)) = A ∩ {g | linOfCoords F V (2 * t) g (x - y) = 0} := by
      simp only [hN, Function.uncurry_apply_pair, Sym2.lift_mk]
      ext g
      simp [map_sub, sub_eq_zero]
    rw [this]
    exact key2 (sub_ne_zero.2 hne)
  have hdiff : K * μ (A \ E) ≤ (U.card : ENNReal) * μ A := by
    calc K * μ (A \ E) ≤ K * ∑ s ∈ U, μ (N s) := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ s ∈ U, K * μ (N s) := by rw [Finset.mul_sum]
      _ ≤ ∑ _s ∈ U, μ A := Finset.sum_le_sum hNs
      _ = (U.card : ENNReal) * μ A := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : 2 * U.card ≤ Fintype.card (Fin (2 * t) → F) := by
    rw [hUcard, Nat.choose_two_right]
    have h1 : 2 * (B.card * (B.card - 1) / 2) ≤ B.card * (B.card - 1) := Nat.mul_div_le _ _
    have h2 : B.card * (B.card - 1) ≤ B.card * B.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h3 : B.card * B.card ≤ Fintype.card F ^ t * Fintype.card F ^ t := Nat.mul_le_mul hB hB
    have h4 : Fintype.card (Fin (2 * t) → F) = Fintype.card F ^ t * Fintype.card F ^ t := by
      rw [Fintype.card_fun, Fintype.card_fin, ← pow_add, two_mul]
    omega
  have hdiff2 : 2 * μ (A \ E) ≤ μ A := by
    have : K * (2 * μ (A \ E)) ≤ K * μ A := by
      calc K * (2 * μ (A \ E)) = 2 * (K * μ (A \ E)) := by ring
        _ ≤ 2 * ((U.card : ENNReal) * μ A) := by gcongr
        _ = ((2 * U.card : ℕ) : ENNReal) * μ A := by push_cast; ring
        _ ≤ K * μ A := by
          gcongr
          rw [hK]; exact_mod_cast hcard
    exact (ENNReal.mul_le_mul_iff_right hK0 hKtop).1 this
  have hAE : μ A ≤ 2 * μ E := by
    have h1 : μ A ≤ μ E + μ (A \ E) := by
      calc μ A ≤ μ (E ∪ (A \ E)) := measure_mono (by
              intro g hg
              by_cases hgE : g ∈ E
              · exact Or.inl hgE
              · exact Or.inr ⟨hg, hgE⟩)
        _ ≤ μ E + μ (A \ E) := measure_union_le _ _
    have h2 : μ A + μ A ≤ 2 * μ E + μ A := by
      calc μ A + μ A = 2 * μ A := by ring
        _ ≤ 2 * (μ E + μ (A \ E)) := by gcongr
        _ = 2 * μ E + 2 * μ (A \ E) := by ring
        _ ≤ 2 * μ E + μ A := by gcongr
    exact (ENNReal.add_le_add_iff_right hAfin).1 h2
  unfold probSurj
  change 1 / 2 ≤ (μ E).toReal / (μ A).toReal
  have hApos : 0 < (μ A).toReal := ENNReal.toReal_pos hA0 hAfin
  rw [le_div_iff₀ hApos]
  have : (μ A).toReal ≤ (2 * μ E).toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) hEfin) hAE
  rw [ENNReal.toReal_mul] at this
  simp at this
  linarith
