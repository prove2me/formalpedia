-- Prove2me | solution 1 for LabelSymmetricCollision215.Collision.theorem_4_15
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T03:10:14.221484+00:00
-- url     : https://prove2.me/submissions/e64ac62a-d201-4717-acb7-eb976d156ada
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_8f.hex_34.Def_LabelSymmetricCollision215_Collision_Specht
import Theorems.hex_41.hex_2c.Thm_LabelSymmetricCollision215_Collision_claim_4_13
import Theorems.hex_47.hex_26.Thm_LabelSymmetricCollision215_Collision_fact_4_14
import Theorems.hex_a3.hex_f8.Thm_LabelSymmetricCollision215_Collision_theorem_4_6
import Theorems.hex_a3.hex_19.Thm_LabelSymmetricCollision215_Collision_theorem_4_7
import Theorems.hex_36.hex_75.Thm_LabelSymmetricCollision215_Collision_lemma_4_11

set_option autoImplicit false

namespace LabelSymmetricCollision215.Collision
attribute [local instance] Classical.propDecidable

theorem c415_mat_apply {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) (v : H κ)
    (a : ι) : mat m v a = ∑ b, m a b * v b := by
  simp [mat, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

lemma c415_mask_apply {ι : Type} [Fintype ι] (p : ι → Prop) (φ : H ι) (i : ι) :
    (mask p φ) i = if p i then φ i else 0 := by
  simp [mask, mat, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]

variable {M N : ℕ} [NeZero N] {W : Type} [Fintype W]

lemma c415_da_apply (σ : Equiv.Perm (ZMod N)) (x : H (Reg M N W × DB M N))
    (r : Reg M N W) (d : DB M N) :
    databaseAction M N W σ x (r, d) = x (r, fun i => Option.map σ.symm (d i)) := by
  let Am : Matrix (Reg M N W × DB M N) (Reg M N W × DB M N) ℂ :=
    fun a b => if a.1 = b.1 ∧ a.2 = (fun x => Option.map σ (b.2 x)) then 1 else 0
  have hA : databaseAction M N W σ = mat Am := rfl
  rw [hA, c415_mat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single (fun i => Option.map σ.symm (d i))]
    · have hd : d = fun x => Option.map σ ((fun i => Option.map σ.symm (d i)) x) := by
        funext x
        simp [Option.map_map]
      simp only [Am, true_and]
      rw [if_pos hd, one_mul]
    · intro b _ hb
      simp only [Am, true_and]
      rw [if_neg, zero_mul]
      intro hd
      apply hb
      funext x
      rw [hd]
      simp [Option.map_map]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro r' _ hr'
    apply Finset.sum_eq_zero
    intro b _
    simp only [Am]
    rw [if_neg (fun h => hr' h.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The database action as a representation. -/
noncomputable def c415_rho : Representation ℂ (Equiv.Perm (ZMod N)) (H (Reg M N W × DB M N)) where
  toFun σ := (databaseAction M N W σ).toLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    ext ⟨r, d⟩
    simp only [ContinuousLinearMap.coe_coe, c415_da_apply, Module.End.one_apply]
    have hd : (fun i => Option.map (⇑(Equiv.symm (1 : Equiv.Perm (ZMod N)))) (d i)) = d := by
      funext i
      cases d i <;> rfl
    rw [hd]
  map_mul' σ τ := by
    apply LinearMap.ext
    intro x
    ext ⟨r, d⟩
    simp only [ContinuousLinearMap.coe_coe, c415_da_apply, Module.End.mul_apply]
    have hd : (fun i => Option.map (⇑(Equiv.symm (σ * τ))) (d i)) =
        fun i => Option.map (⇑(Equiv.symm τ)) (Option.map (⇑(Equiv.symm σ)) (d i)) := by
      funext i
      rw [Option.map_map]
      rfl
    rw [hd]

lemma c415_occ_map (σ : Equiv.Perm (ZMod N)) (d : DB M N) :
    occupied (fun i => Option.map σ.symm (d i)) = occupied d := by
  ext i
  simp [occupied]

lemma c415_sector_da (η : Reg M N W) (I : Finset (Fin M)) (σ : Equiv.Perm (ZMod N))
    (x : H (Reg M N W × DB M N)) :
    sectorProjection η I (databaseAction M N W σ x) =
      databaseAction M N W σ (sectorProjection η I x) := by
  ext ⟨r, d⟩
  unfold sectorProjection
  rw [c415_mask_apply, c415_da_apply, c415_da_apply, c415_mask_apply]
  simp only [c415_occ_map]

/-- The database with values `y` on `I` (in increasing order) and empty elsewhere. -/
noncomputable def c415_db (I : Finset (Fin M)) (y : Tuple N I.card) : DB M N :=
  fun i => if h : i ∈ I then some (y ((I.orderIsoOfFin rfl).symm ⟨i, h⟩)) else none

lemma c415_db_spec (η : Reg M N W) (I : Finset (Fin M)) (y : Tuple N I.card)
    (a : Reg M N W × DB M N) :
    (a.1 = η ∧ occupied a.2 = I ∧ ∀ j : Fin I.card, a.2 (I.orderEmbOfFin rfl j) = some (y j)) ↔
      a = (η, c415_db I y) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext h1 ?_
    funext i
    simp only [c415_db]
    by_cases hi : i ∈ I
    · rw [dif_pos hi]
      have := h3 ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)
      have he : I.orderEmbOfFin rfl ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩) = i := by
        rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
      rw [he] at this
      exact this
    · rw [dif_neg hi]
      have : i ∉ occupied a.2 := by rw [h2]; exact hi
      simpa [occupied] using this
  · rintro rfl
    refine ⟨rfl, ?_, ?_⟩
    · ext i
      simp [occupied, c415_db]
    · intro j
      simp only [c415_db]
      have hm : I.orderEmbOfFin rfl j ∈ I := Finset.orderEmbOfFin_mem I rfl j
      rw [dif_pos hm]
      have hsub : (⟨I.orderEmbOfFin rfl j, hm⟩ : I) = I.orderIsoOfFin rfl j :=
        Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ _).symm
      rw [hsub, OrderIso.symm_apply_apply]

lemma c415_sectorMap_apply (η : Reg M N W) (I : Finset (Fin M)) (x : H (Reg M N W × DB M N))
    (y : Tuple N I.card) : sectorMap η I x y = x (η, c415_db I y) := by
  let Sm : Matrix (Tuple N I.card) (Reg M N W × DB M N) ℂ := fun y a =>
    if a.1 = η ∧ occupied a.2 = I ∧ ∀ j : Fin I.card, a.2 (I.orderEmbOfFin rfl j) = some (y j)
    then 1 else 0
  have hS : sectorMap η I = mat Sm := rfl
  rw [hS, c415_mat_apply, Finset.sum_eq_single (η, c415_db I y)]
  · have h1 : Sm y (η, c415_db I y) = 1 := if_pos ((c415_db_spec η I y _).mpr rfl)
    rw [h1, one_mul]
  · intro a _ ha
    have h0 : Sm y a = 0 := if_neg (fun h => ha ((c415_db_spec η I y a).mp h))
    rw [h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h


lemma c415_tuple_apply {s : ℕ} (σ : Equiv.Perm (ZMod N)) (v : H (Tuple N s)) (y : Tuple N s) :
    tupleAction N s σ v y = v (σ.symm ∘ y) := by
  let Tm : Matrix (Tuple N s) (Tuple N s) ℂ := fun y z => if y = σ ∘ z then 1 else 0
  have hT : tupleAction N s σ = mat Tm := rfl
  rw [hT, c415_mat_apply, Finset.sum_eq_single (σ.symm ∘ y)]
  · have h1 : Tm y (σ.symm ∘ y) = 1 := if_pos (by funext i; simp)
    rw [h1, one_mul]
  · intro z _ hz
    have h0 : Tm y z = 0 := by
      apply if_neg
      rintro rfl
      apply hz
      funext i
      simp
    rw [h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma c415_sectorMap_equiv (η : Reg M N W) (I : Finset (Fin M)) (σ : Equiv.Perm (ZMod N))
    (x : H (Reg M N W × DB M N)) :
    sectorMap η I (databaseAction M N W σ x) = tupleAction N I.card σ (sectorMap η I x) := by
  ext y
  rw [c415_tuple_apply, c415_sectorMap_apply, c415_sectorMap_apply, c415_da_apply]
  have hd : (fun i => Option.map σ.symm (c415_db I y i)) = c415_db I (σ.symm ∘ y) := by
    funext i
    simp only [c415_db, Function.comp_apply]
    by_cases hi : i ∈ I
    · rw [dif_pos hi, dif_pos hi]
      rfl
    · rw [dif_neg hi, dif_neg hi]
      rfl
  rw [hd]

lemma c415_db_emb (I : Finset (Fin M)) (y : Tuple N I.card) (j : Fin I.card) :
    c415_db I y (I.orderEmbOfFin rfl j) = some (y j) := by
  have hm : I.orderEmbOfFin rfl j ∈ I := Finset.orderEmbOfFin_mem I rfl j
  simp only [c415_db]
  rw [dif_pos hm]
  have hsub : (⟨I.orderEmbOfFin rfl j, hm⟩ : I) = I.orderIsoOfFin rfl j :=
    Subtype.ext (Finset.coe_orderIsoOfFin_apply _ _ _).symm
  rw [hsub, OrderIso.symm_apply_apply]

lemma c415_db_occ (I : Finset (Fin M)) (y : Tuple N I.card) : occupied (c415_db I y) = I := by
  ext i
  simp [occupied, c415_db]

lemma c415_db_inj (I : Finset (Fin M)) : Function.Injective (c415_db (N := N) I) := by
  intro y y' h
  funext j
  have h1 := c415_db_emb I y j
  rw [h, c415_db_emb] at h1
  exact (Option.some.inj h1).symm

/-- The sector map is isometric on its sector. -/
lemma c415_sector_norm (η : Reg M N W) (I : Finset (Fin M)) (x : H (Reg M N W × DB M N)) :
    ‖sectorMap η I x‖ = ‖sectorProjection η I x‖ := by
  have h2 : ‖sectorMap η I x‖ ^ 2 = ‖sectorProjection η I x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [c415_sectorMap_apply]
    unfold sectorProjection
    simp only [c415_mask_apply]
    refine Fintype.sum_of_injective (fun y => (η, c415_db I y)) ?_ _ _ ?_ ?_
    · intro y y' h
      exact c415_db_inj I (congrArg Prod.snd h)
    · intro a ha
      rw [if_neg]
      · simp
      rintro ⟨h1, h2⟩
      apply ha
      have hsome : ∀ j : Fin I.card, (a.2 (I.orderEmbOfFin rfl j)).isSome := by
        intro j
        have hm : I.orderEmbOfFin rfl j ∈ occupied a.2 := by
          rw [h2]
          exact Finset.orderEmbOfFin_mem I rfl j
        simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact Option.isSome_iff_ne_none.mpr hm
      refine ⟨fun j => (a.2 (I.orderEmbOfFin rfl j)).get (hsome j), ?_⟩
      exact ((c415_db_spec η I _ a).mp ⟨h1, h2, fun j => by simp⟩).symm
    · intro y
      simp [c415_db_occ]
  have := congrArg Real.sqrt h2
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this

lemma c415_compress_apply (x : H (Reg M N W × Input M N)) (a : Reg M N W × DB M N) :
    compress M N W x a = ∑ f : Input M N, (∏ i, compressCell N (a.2 i) (f i)) * x (a.1, f) := by
  let Cm : Matrix (Reg M N W × DB M N) (Reg M N W × Input M N) ℂ :=
    fun a b => if a.1 = b.1 then ∏ x, compressCell N (a.2 x) (b.2 x) else 0
  have hC : compress M N W = mat Cm := rfl
  rw [hC, c415_mat_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · simp [Cm]
  · intro r _ hr
    apply Finset.sum_eq_zero
    intro f _
    simp only [Cm]
    rw [if_neg (Ne.symm hr), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem c415_adj {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ ℂ) :
    (mat m).adjoint = mat m.conjTranspose := by
  unfold mat
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl

lemma c415_swap_none_some (y : ZMod N) :
    swapCell N none (some y) = 1 / ((Real.sqrt N : ℝ) : ℂ) := by
  simp [swapCell, emptyAmplitude, uniformAmplitude]

lemma c415_swap_some_some (y y' : ZMod N) :
    swapCell N (some y) (some y') = (if y = y' then 1 else 0) - 1 / (N : ℂ) := by
  have hs : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = N := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N)]
    push_cast
    rfl
  simp only [swapCell, emptyAmplitude, uniformAmplitude, Option.some.injEq, reduceCtorEq,
    if_false, mul_zero, sub_zero, add_zero, zero_mul]
  rw [div_mul_div_comm, one_mul, hs]

lemma c415_cc_star (a : Option (ZMod N)) (y : ZMod N) :
    star (compressCell N a y) = compressCell N a y := by
  rcases a with _ | z
  · simp only [compressCell, c415_swap_none_some]
    rw [star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  · simp only [compressCell, c415_swap_some_some]
    rw [star_sub, star_div₀, star_one, Complex.star_def, Complex.conj_natCast]
    split_ifs <;> simp

lemma c415_kappa_none_some (b : ZMod N) :
    ∑ v : ZMod N, compressCell N none v * compressCell N (some b) v = 0 := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [compressCell, c415_swap_none_some, c415_swap_some_some]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  field_simp
  ring

lemma c415_kappa_some_none (b : ZMod N) :
    ∑ v : ZMod N, compressCell N (some b) v * compressCell N none v = 0 := by
  rw [← c415_kappa_none_some b]
  apply Finset.sum_congr rfl
  intro v _
  ring


lemma c415_adjoint_apply (z : H (Reg M N W × DB M N)) (r : Reg M N W) (f : Input M N) :
    (compress M N W).adjoint z (r, f) =
      ∑ d : DB M N, (∏ i, compressCell N (d i) (f i)) * z (r, d) := by
  let Cm : Matrix (Reg M N W × DB M N) (Reg M N W × Input M N) ℂ :=
    fun a b => if a.1 = b.1 then ∏ x, compressCell N (a.2 x) (b.2 x) else 0
  have hC : compress M N W = mat Cm := rfl
  have hadj : (compress M N W).adjoint = mat Cm.conjTranspose := by rw [hC, c415_adj]
  rw [hadj, c415_mat_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
  · apply Finset.sum_congr rfl
    intro d _
    have e : Cm.conjTranspose (r, f) (r, d) = ∏ i, compressCell N (d i) (f i) := by
      rw [Matrix.conjTranspose_apply]
      simp only [Cm, if_true]
      rw [star_prod]
      exact Finset.prod_congr rfl (fun i _ => c415_cc_star _ _)
    rw [e]
  · intro r' _ hr'
    apply Finset.sum_eq_zero
    intro d _
    have e : Cm.conjTranspose (r, f) (r', d) = 0 := by
      rw [Matrix.conjTranspose_apply]
      simp only [Cm]
      rw [if_neg hr', star_zero]
    rw [e, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma c415_pcomp_apply (z : H (Reg M N W × DB M N)) (r : Reg M N W) (d : DB M N) :
    compressedProjection M N W z (r, d) =
      ∑ d' : DB M N, (∑ f : Input M N, (∏ i, compressCell N (d i) (f i)) *
        (∏ i, compressCell N (d' i) (f i))) * z (r, d') := by
  unfold compressedProjection
  rw [ContinuousLinearMap.comp_apply, c415_compress_apply]
  simp only [c415_adjoint_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d' _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f _
  ring

omit [Fintype W] in
lemma c415_K_zero (d d' : DB M N) (h : occupied d ≠ occupied d') :
    ∑ f : Input M N, (∏ i, compressCell N (d i) (f i)) * (∏ i, compressCell N (d' i) (f i)) = 0 := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i v => compressCell N (d i) v * compressCell N (d' i) v)]
  obtain ⟨i, hi⟩ : ∃ i, ¬ ((d i = none) ↔ (d' i = none)) := by
    by_contra hall
    push_neg at hall
    apply h
    ext i
    simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (hall i)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rcases hd : d i with _ | a <;> rcases hd' : d' i with _ | b
  · simp [hd, hd'] at hi
  · exact c415_kappa_none_some b
  · exact c415_kappa_some_none a
  · simp [hd, hd'] at hi

lemma c415_pcomp_sector (η : Reg M N W) (I : Finset (Fin M)) (x : H (Reg M N W × DB M N)) :
    compressedProjection M N W (sectorProjection η I x) =
      sectorProjection η I (compressedProjection M N W x) := by
  ext ⟨r, d⟩
  rw [c415_pcomp_apply]
  unfold sectorProjection
  rw [c415_mask_apply, c415_pcomp_apply]
  simp only [c415_mask_apply]
  by_cases h : r = η ∧ occupied d = I
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro d' _
    by_cases h' : occupied d' = I
    · rw [if_pos ⟨h.1, h'⟩]
    · rw [if_neg (fun hh => h' hh.2), c415_K_zero d d' (by rw [h.2]; exact Ne.symm h')]
      simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro d' _
    by_cases h' : r = η ∧ occupied d' = I
    · rw [if_pos h', c415_K_zero d d' ?_, zero_mul]
      intro heq
      exact h ⟨h'.1, heq.trans h'.2⟩
    · rw [if_neg h', mul_zero]


omit [NeZero N] in
lemma c415_basis_tuple {s : ℕ} [NeZero N] (σ : Equiv.Perm (ZMod N)) (y : Tuple N s) :
    tupleAction N s σ (basis y) = basis (σ ∘ y) := by
  ext z
  rw [c415_tuple_apply]
  simp only [basis, PiLp.toLp_apply]
  have : (σ.symm ∘ z = y) ↔ (z = σ ∘ y) := by
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      funext i
      simp
  by_cases h : z = σ ∘ y
  · rw [if_pos (this.mpr h), if_pos h]
  · rw [if_neg (fun e => h (this.mp e)), if_neg h]

lemma c415_F_inv {s : ℕ} (σ : Equiv.Perm (ZMod N)) (v : H (Tuple N s))
    (hv : v ∈ freeTensor N s) : tupleAction N s σ v ∈ freeTensor N s := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨y, rfl⟩ := hw
    rw [c415_basis_tuple]
    exact Submodule.subset_span ⟨⟨σ ∘ y.val, σ.injective.comp y.2⟩, rfl⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

lemma c415_W_inv {s : ℕ} (σ : Equiv.Perm (ZMod N)) (v : H (Tuple N s))
    (hv : v ∈ wTensor N s) : tupleAction N s σ v ∈ wTensor N s := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u, hu, rfl⟩ := hw
    apply Submodule.subset_span
    refine ⟨fun r => WithLp.toLp 2 (fun a => u r (σ.symm a)), ?_, ?_⟩
    · intro r
      have h := hu r
      simp only [zeroSum, LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at h ⊢
      ext ⟨⟩
      have h2 := c415_mat_apply (fun (_ : Unit) (_ : ZMod N) => (1 / (Real.sqrt N : ℂ))) (u r) ()
      rw [h] at h2
      simp only [PiLp.zero_apply] at h2 ⊢
      refine (c415_mat_apply (fun (_ : Unit) (_ : ZMod N) => (1 / (Real.sqrt N : ℂ))) _ ()).trans ?_
      simp only [PiLp.toLp_apply, WithLp.ofLp_toLp]
      rw [h2]
      exact Equiv.sum_comp σ.symm (fun b => (1 / (Real.sqrt N : ℂ)) * u r b)
    · ext y
      rw [c415_tuple_apply]
      simp [Function.comp_apply]
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [map_smul]
    exact Submodule.smul_mem _ c ha

lemma c415_inter_inv {s : ℕ} (σ : Equiv.Perm (ZMod N)) (v : H (Tuple N s))
    (hv : v ∈ intersection N s) : tupleAction N s σ v ∈ intersection N s :=
  ⟨c415_F_inv σ v hv.1, c415_W_inv σ v hv.2⟩

lemma c415_tuple_inner {s : ℕ} (σ : Equiv.Perm (ZMod N)) (v w : H (Tuple N s)) :
    inner ℂ (tupleAction N s σ v) w = inner ℂ v (tupleAction N s σ⁻¹ w) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply]
  have := Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl (Fin s)) σ)
    (fun y : Tuple N s => w y * star (tupleAction N s σ v y))
  rw [← this]
  apply Finset.sum_congr rfl
  intro z _
  rw [c415_tuple_apply, c415_tuple_apply]
  have e1 : ⇑σ.symm ∘ ((Equiv.refl (Fin s)).arrowCongr σ) z = z := by
    funext i
    simp [Equiv.arrowCongr_apply]
  have e2 : ((Equiv.refl (Fin s)).arrowCongr σ) z = ⇑(σ⁻¹).symm ∘ z := by
    funext i
    simp [Equiv.arrowCongr_apply]
    rfl
  rw [e1, e2]

lemma c415_proj_tuple {s : ℕ} (σ : Equiv.Perm (ZMod N)) (z : H (Tuple N s)) :
    (intersection N s).orthogonalProjectionOnto (tupleAction N s σ z) =
      (intersection N s).orthogonalProjectionOnto
        (tupleAction N s σ ((intersection N s).starProjection z)) := by
  have hsplit : tupleAction N s σ z = tupleAction N s σ ((intersection N s).starProjection z) +
      tupleAction N s σ (z - (intersection N s).starProjection z) := by
    rw [← map_add, add_sub_cancel]
  have hperp : tupleAction N s σ (z - (intersection N s).starProjection z) ∈
      (intersection N s)ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← inner_conj_symm, c415_tuple_inner,
      Submodule.inner_left_of_mem_orthogonal (c415_inter_inv σ⁻¹ w hw)
        (Submodule.sub_starProjection_mem_orthogonal z), map_zero]
  rw [hsplit, map_add, (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr hperp, add_zero]


lemma c415_mask_le {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) : ‖mask p v‖ ≤ ‖v‖ := by
  have h : ‖mask p v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro a _
    rw [c415_mask_apply]
    split_ifs
    · exact le_refl _
    · simp
  have h' := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h'

lemma c415_norm_sq_mask {ι : Type} [Fintype ι] (p : ι → Prop) (v : H ι) :
    ‖mask p v‖ ^ 2 = ∑ a, if p a then ‖v a‖ ^ 2 else 0 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro a _
  rw [c415_mask_apply]
  split_ifs <;> simp

lemma c415_sector_regroup (s : ℕ) (g : Reg M N W × DB M N → ℝ) :
    ∑ η : Reg M N W, ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin M) => I.card = s),
      ∑ a : Reg M N W × DB M N, (if a.1 = η ∧ occupied a.2 = I then g a else 0) =
    ∑ a : Reg M N W × DB M N, if (occupied a.2).card = s then g a else 0 := by
  rw [Finset.sum_congr rfl (fun η _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a.1]
  · by_cases ha : (occupied a.2).card = s
    · rw [if_pos ha, Finset.sum_eq_single (occupied a.2)]
      · simp
      · intro I _ hI
        rw [if_neg]
        rintro ⟨-, h⟩
        exact hI h.symm
      · intro h
        exfalso
        exact h (by simp [ha])
    · rw [if_neg ha]
      apply Finset.sum_eq_zero
      intro I hI
      rw [if_neg]
      rintro ⟨-, h⟩
      exact ha (h ▸ (Finset.mem_filter.mp hI).2)
  · intro η _ hη
    apply Finset.sum_eq_zero
    intro I _
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hη h.symm
  · intro h
    exact absurd (Finset.mem_univ _) h


lemma c415_sp_idem (η : Reg M N W) (I : Finset (Fin M)) (x : H (Reg M N W × DB M N)) :
    sectorProjection η I (sectorProjection η I x) = sectorProjection η I x := by
  ext a
  unfold sectorProjection
  rw [c415_mask_apply, c415_mask_apply]
  by_cases h : a.1 = η ∧ occupied a.2 = I <;> simp [h]

lemma c415_sp_free (η : Reg M N W) (I : Finset (Fin M)) (x : H (Reg M N W × DB M N)) :
    sectorProjection η I (freeProjection M N W (sectorProjection η I x)) =
      freeProjection M N W (sectorProjection η I x) := by
  ext a
  unfold sectorProjection freeProjection
  simp only [c415_mask_apply]
  by_cases h1 : a.1 = η ∧ occupied a.2 = I <;> by_cases h2 : HasCollision a.2 <;> simp [h1, h2]

lemma c415_sp_basis (η : Reg M N W) (I : Finset (Fin M)) (x : H (Reg M N W × DB M N)) :
    sectorProjection η I (basisProjection η x) = sectorProjection η I x := by
  ext a
  unfold sectorProjection basisProjection
  simp only [c415_mask_apply]
  by_cases h1 : a.1 = η ∧ occupied a.2 = I
  · simp [h1]
  · simp [h1]

lemma c415_sum_free (φ : H (Reg M N W × DB M N)) (s : ℕ) :
    ‖freeProjection M N W (occupancyProjection M N W s φ)‖ ^ 2 =
      ∑ η : Reg M N W, ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin M) => I.card = s),
        ‖freeProjection M N W (sectorProjection η I φ)‖ ^ 2 := by
  have e1 : ∀ (η : Reg M N W) (I : Finset (Fin M)),
      ‖freeProjection M N W (sectorProjection η I φ)‖ ^ 2 =
        ∑ a : Reg M N W × DB M N, if a.1 = η ∧ occupied a.2 = I then
          (if ¬ HasCollision a.2 then ‖φ a‖ ^ 2 else 0) else 0 := by
    intro η I
    unfold freeProjection sectorProjection
    rw [c415_norm_sq_mask]
    apply Finset.sum_congr rfl
    intro a _
    rw [c415_mask_apply]
    by_cases h1 : a.1 = η ∧ occupied a.2 = I <;> by_cases h2 : HasCollision a.2 <;> simp [h1, h2]
  simp_rw [e1]
  rw [c415_sector_regroup s (fun a => if ¬ HasCollision a.2 then ‖φ a‖ ^ 2 else 0)]
  unfold freeProjection occupancyProjection
  rw [c415_norm_sq_mask]
  apply Finset.sum_congr rfl
  intro a _
  rw [c415_mask_apply]
  by_cases h1 : (occupied a.2).card = s <;> by_cases h2 : HasCollision a.2 <;> simp [h1, h2]

lemma c415_sum_occ (φ : H (Reg M N W × DB M N)) (s : ℕ) :
    ‖occupancyProjection M N W s φ‖ ^ 2 =
      ∑ η : Reg M N W, ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin M) => I.card = s),
        ‖sectorProjection η I φ‖ ^ 2 := by
  have e1 : ∀ (η : Reg M N W) (I : Finset (Fin M)),
      ‖sectorProjection η I φ‖ ^ 2 =
        ∑ a : Reg M N W × DB M N, if a.1 = η ∧ occupied a.2 = I then ‖φ a‖ ^ 2 else 0 := by
    intro η I
    unfold sectorProjection
    rw [c415_norm_sq_mask]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : a.1 = η ∧ occupied a.2 = I <;> simp [h]
  simp_rw [e1]
  rw [c415_sector_regroup s (fun a => ‖φ a‖ ^ 2)]
  unfold occupancyProjection
  rw [c415_norm_sq_mask]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (occupied a.2).card = s <;> simp [h]

end LabelSymmetricCollision215.Collision


/-- `C(N,k) ≥ N · r^{k-1}` for `1 ≤ k ≤ r - 1` where `r = √N`. -/
lemma c415_choose_lower (N k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : r = Real.sqrt N) (hr3 : 3 ≤ r)
    (hkr : (k : ℝ) + 1 ≤ r) :
    (N : ℝ) * r ^ (k - 1) ≤ (Nat.choose N k : ℝ) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      simp
    · have ih' := ih hpos (by push_cast at hkr; linarith)
      have hN : (N : ℝ) = r ^ 2 := by
        rw [hr, Real.sq_sqrt (Nat.cast_nonneg N)]
      have hkN : k < N := by
        have : (k : ℝ) < N := by
          rw [hN]
          push_cast at hkr
          nlinarith
        exact_mod_cast this
      have hrec := Nat.choose_succ_right_eq N k
      have hrec' : (Nat.choose N (k + 1) : ℝ) * ((k : ℝ) + 1) =
          (Nat.choose N k : ℝ) * ((N : ℝ) - k) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hrec
        push_cast [Nat.cast_sub hkN.le] at this
        linarith
      -- `(N - k) ≥ r (k + 1)`
      have hfac : r * ((k : ℝ) + 1) ≤ (N : ℝ) - k := by
        push_cast at hkr
        rw [hN]
        nlinarith
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hC0 : (0 : ℝ) ≤ Nat.choose N k := Nat.cast_nonneg _
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
      have : (N : ℝ) * (r ^ (k - 1) * r) * ((k : ℝ) + 1) ≤ (Nat.choose N (k + 1) : ℝ) * ((k : ℝ) + 1) := by
        rw [hrec']
        have hr0 : 0 ≤ r := by linarith
        calc (N : ℝ) * (r ^ (k - 1) * r) * ((k : ℝ) + 1) = (N : ℝ) * r ^ (k - 1) * (r * ((k : ℝ) + 1)) := by ring
          _ ≤ (Nat.choose N k : ℝ) * (r * ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right ih' (by positivity)
          _ ≤ (Nat.choose N k : ℝ) * ((N : ℝ) - k) := mul_le_mul_of_nonneg_left hfac hC0
      exact le_of_mul_le_mul_right this hk1

/-- The binomial lower bound used in Theorem 4.15. -/
lemma c415_binom (N s : ℕ) (hN : 9 ≤ N) (hs3 : 3 ≤ s) (hsN : (s : ℝ) ≤ Real.sqrt N) :
    Real.sqrt N ^ s ≤ (Nat.choose N s : ℝ) - Nat.choose N (s - 1) := by
  set r := Real.sqrt N with hr
  have hN9 : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hr3 : 3 ≤ r := by
    have : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hr, ← this]
    exact Real.sqrt_le_sqrt hN9
  have hNr : (N : ℝ) = r ^ 2 := by rw [hr, Real.sq_sqrt (Nat.cast_nonneg N)]
  have hlow := c415_choose_lower N (s - 1) (by omega) r hr hr3
    (by rw [Nat.cast_sub (by omega : 1 ≤ s)]; push_cast; linarith)
  have hsN' : s - 1 < N := by
    have : (s : ℝ) < N := by rw [hNr]; nlinarith
    have : s < N := by exact_mod_cast this
    omega
  have hrec := Nat.choose_succ_right_eq N (s - 1)
  rw [show s - 1 + 1 = s by omega] at hrec
  have hrec' : (Nat.choose N s : ℝ) * (s : ℝ) =
      (Nat.choose N (s - 1) : ℝ) * ((N : ℝ) - s + 1) := by
    have := congrArg (fun n : ℕ => (n : ℝ)) hrec
    push_cast [Nat.cast_sub hsN'.le, Nat.cast_sub (by omega : 1 ≤ s)] at this
    linarith
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  -- difference formula
  have hdiff : ((Nat.choose N s : ℝ) - Nat.choose N (s - 1)) * s =
      (Nat.choose N (s - 1) : ℝ) * ((N : ℝ) - 2 * s + 1) := by
    rw [sub_mul, hrec']
    ring
  have hNs : (s : ℝ) ≤ (N : ℝ) - 2 * s + 1 := by
    rw [hNr]
    nlinarith
  have hrs : r ^ s = (N : ℝ) * r ^ (s - 1 - 1) := by
    rw [hNr, ← pow_add]
    congr 1
    omega
  have key : r ^ s * s ≤ ((Nat.choose N s : ℝ) - Nat.choose N (s - 1)) * s := by
    rw [hdiff]
    have hr0 : 0 ≤ r := by linarith
    calc r ^ s * s ≤ r ^ s * ((N : ℝ) - 2 * s + 1) :=
          mul_le_mul_of_nonneg_left hNs (by positivity)
      _ = (N : ℝ) * r ^ (s - 1 - 1) * ((N : ℝ) - 2 * s + 1) := by rw [hrs]
      _ ≤ (Nat.choose N (s - 1) : ℝ) * ((N : ℝ) - 2 * s + 1) :=
          mul_le_mul_of_nonneg_right hlow (by linarith)
  exact le_of_mul_le_mul_right key hs0


open LabelSymmetricCollision215.Collision in
/-- Magniez–Zur, Theorem 4.15, PDF 31 / printed 29. -/
theorem solution {M N : ℕ} {W : Type} [Fintype W] [DecidableEq W] [NeZero N]
    (hM : 0 < M) (S : ℝ) (hN : 9 ≤ N) (hS : logTwo N ≤ S)
    (t : ℕ) (ht : (t : ℝ) ≤ Real.sqrt N)
    (φ : H (Reg M N W × DB M N))
    (hcomp : compressedProjection M N W φ = φ)
    (hsupp : SupportedAtMost t φ) (horbit : OrbitBound S φ) : ∀ s ≤ t,
    ‖freeProjection M N W (occupancyProjection M N W s φ)‖^2 ≤
      if (s : ℝ) ≤ 2*S/logTwo N then ‖occupancyProjection M N W s φ‖^2
      else (2*(s : ℝ)-2)/N * ‖occupancyProjection M N W s φ‖^2 := by
  intro s hst
  split_ifs with hsB
  · exact pow_le_pow_left₀ (norm_nonneg _) (c415_mask_le _ _) 2
  push_neg at hsB
  have hN9 : (9 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 < logTwo N := by
    unfold logTwo
    apply div_pos
    · apply Real.log_pos
      linarith
    · exact Real.log_pos (by norm_num)
  have hB2 : 2 ≤ 2 * S / logTwo N := by
    rw [le_div_iff₀ hlog]
    linarith
  have hs3r : (2 : ℝ) < s := lt_of_le_of_lt hB2 hsB
  have hs3 : 3 ≤ s := by
    have : (2 : ℕ) < s := by exact_mod_cast hs3r
    omega
  have hsN : (s : ℝ) ≤ Real.sqrt N := le_trans (by exact_mod_cast hst) ht
  have hr3 : (3 : ℝ) ≤ Real.sqrt N := by
    have : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt hN9
  have hNr : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg N)).symm
  have h2s : 2 * s ≤ N := by
    have : (2 * s : ℝ) ≤ N := by rw [hNr]; nlinarith
    exact_mod_cast this
  -- `2^S < √N^s`
  have hpow : (2 : ℝ) ^ S < Real.sqrt N ^ s := by
    have e : Real.sqrt N ^ s = (2 : ℝ) ^ ((s : ℝ) * logTwo N / 2) := by
      have hlogb : logTwo N = Real.logb 2 N := rfl
      rw [hlogb, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      conv_lhs => rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hNpos]
      rw [← Real.rpow_mul (by norm_num)]
      congr 1
      ring
    rw [e, Real.rpow_lt_rpow_left_iff (by norm_num)]
    rw [div_lt_iff₀ hlog] at hsB
    linarith
  have hbin := c415_binom N s hN hs3 hsN
  -- the per-sector estimate
  have hsector : ∀ (η : Reg M N W) (I : Finset (Fin M)), I.card = s →
      ‖freeProjection M N W (sectorProjection η I φ)‖ ^ 2 ≤
        (2 * (s : ℝ) - 2) / N * ‖sectorProjection η I φ‖ ^ 2 := by
    intro η I hI
    subst hI
    have hs1 : 1 ≤ I.card := by omega
    set x := sectorProjection η I φ with hx
    set u := sectorMap η I x with hu
    -- `u ∈ W`
    have h413 := claim_4_13 hM η I
    have hxc : compressedProjection M N W x = x := by
      rw [hx, c415_pcomp_sector, hcomp]
    have huW : (wTensor N I.card).starProjection u = u := by
      have := congrArg (fun F => F φ) h413.1
      simp only [ContinuousLinearMap.comp_apply] at this
      rw [← hx, hxc] at this
      exact this.symm
    have hFu : sectorMap η I (freeProjection M N W x) = (freeTensor N I.card).starProjection u := by
      have := congrArg (fun F => F φ) h413.2
      simp only [ContinuousLinearMap.comp_apply] at this
      exact this
    -- norms transfer through the sector map
    have hxx : sectorProjection η I x = x := c415_sp_idem η I φ
    have hFx : sectorProjection η I (freeProjection M N W x) = freeProjection M N W x :=
      c415_sp_free η I φ
    have hnu : ‖u‖ = ‖x‖ := by rw [hu, c415_sector_norm, hxx]
    have hnF : ‖freeProjection M N W x‖ = ‖(freeTensor N I.card).starProjection u‖ := by
      rw [← hFu, c415_sector_norm, hFx]
    -- `u ⊥ ∩`
    have huperp : u ∈ (intersection N I.card)ᗮ := by
      by_contra hcon
      rw [← Submodule.orthogonalProjectionOnto_eq_zero_iff] at hcon
      obtain ⟨e, he⟩ := theorem_4_6 N I.card hs1 h2s
      have hne : e ((intersection N I.card).orthogonalProjectionOnto u) ≠ 0 := by
        intro h0
        apply hcon
        exact e.injective (h0.trans e.map_zero.symm)
      obtain ⟨μ, hμ⟩ : ∃ μ, e ((intersection N I.card).orthogonalProjectionOnto u) μ ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hne (funext hall)
      obtain ⟨tt, htt⟩ : ∃ tt, e ((intersection N I.card).orthogonalProjectionOnto u) μ tt ≠ 0 := by
        by_contra hall
        push_neg at hall
        exact hμ (funext hall)
      let B : H (Reg M N W × DB M N) →ₗ[ℂ] Specht (liftedShape h2s μ) :=
        (LinearMap.proj tt) ∘ₗ (LinearMap.proj μ) ∘ₗ e.toLinearMap ∘ₗ
          (intersection N I.card).orthogonalProjectionOnto.toLinearMap ∘ₗ
          (sectorMap η I).toLinearMap ∘ₗ (sectorProjection η I).toLinearMap
      have hBapply : ∀ y, B y = e ((intersection N I.card).orthogonalProjectionOnto
          (sectorMap η I (sectorProjection η I y))) μ tt := fun y => rfl
      have hequiv : ∀ σ y, B (c415_rho σ y) = spechtAction (liftedShape h2s μ) σ (B y) := by
        intro σ y
        rw [hBapply, hBapply]
        show e ((intersection N I.card).orthogonalProjectionOnto
          (sectorMap η I (sectorProjection η I (databaseAction M N W σ y)))) μ tt = _
        rw [c415_sector_da, c415_sectorMap_equiv, c415_proj_tuple]
        rw [show (intersection N I.card).starProjection (sectorMap η I (sectorProjection η I y)) =
          ((intersection N I.card).orthogonalProjectionOnto
            (sectorMap η I (sectorProjection η I y)) : H (Tuple N I.card)) from rfl]
        rw [he σ]
        rfl
      have hbp : sectorProjection η I (basisProjection η φ) = x := c415_sp_basis η I φ
      have hB : B (basisProjection η φ) ≠ 0 := by
        rw [hBapply, hbp]
        exact htt
      let lam : Shape N := ⟨(liftedShape h2s μ).val, (liftedShape h2s μ).2.1,
        le_trans (by
          rw [YoungDiagram.colLen_eq_card]
          exact Finset.card_le_card (Finset.filter_subset _ _)) (le_of_eq (liftedShape h2s μ).2.1)⟩
      have h414 := fact_4_14 (lam := lam) c415_rho (basisProjection η φ) B hequiv hB
      have h47 := theorem_4_7 N I.card hs1 h2s μ
      have horb := horbit η
      have hfin : (Module.finrank ℂ (Specht lam) : ℝ) =
          (Module.finrank ℂ (Specht (liftedShape h2s μ)) : ℝ) := rfl
      have hchain : ((Nat.choose N I.card : ℝ) - Nat.choose N (I.card - 1)) ≤ (2 : ℝ) ^ S := by
        calc ((Nat.choose N I.card : ℝ) - Nat.choose N (I.card - 1))
            ≤ (Module.finrank ℂ (Specht (liftedShape h2s μ)) : ℝ) := h47
          _ = (Module.finrank ℂ (Specht lam) : ℝ) := hfin.symm
          _ ≤ (Module.finrank ℂ (orbitSpan (fun σ => c415_rho σ) (basisProjection η φ)) : ℝ) := by
              exact_mod_cast h414
          _ ≤ (2 : ℝ) ^ S := horb
      linarith
    have h411 := (lemma_4_11 N I.card hs1 h2s).2.2 u huperp
    rw [huW] at h411
    rw [hnF]
    rw [← hnu]
    exact h411
  -- summing over sectors
  have hL := c415_sum_free φ s
  have hR := c415_sum_occ φ s
  rw [hL, hR, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro η _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I hI
  exact hsector η I (Finset.mem_filter.mp hI).2
