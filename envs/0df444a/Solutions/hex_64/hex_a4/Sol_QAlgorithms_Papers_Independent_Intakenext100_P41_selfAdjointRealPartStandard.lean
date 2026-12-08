-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P41.selfAdjointRealPartStandard
-- status  : ACCEPTED   (prove)
-- author  : @sattath
-- created : 2026-12-08T06:51:08.806169+00:00
-- url     : https://prove2.me/submissions/dbf84e85-2741-4c43-908b-4e0cefc91080

-- Proved automatically by prove2me-at-weekly-reset (https://github.com/sattath/prove2me-at-weekly-reset), an unattended Claude Code agent.
import Definitions.hex_9b.hex_38.Def_QAlgorithms_Papers_Independent_Intakenext100_P41

noncomputable section

open scoped BigOperators

open MeasureTheory Set

open QAlgorithms.Papers.Independent.Intakenext100.P41

section StandardRealPartSol

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal

/-- Self-adjoint parts of an element of a von Neumann algebra. -/
lemma sa_decomp (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) (ha : a ∈ M) :
    ∃ b c : H →L[ℂ] H, b ∈ M ∧ c ∈ M ∧ IsSelfAdjoint b ∧ IsSelfAdjoint c ∧
      a = b + Complex.I • c := by
  have hs : star a ∈ M := star_mem ha
  refine ⟨(1/2 : ℂ) • (a + star a), (-(Complex.I / 2)) • (a - star a), ?_, ?_, ?_, ?_, ?_⟩
  · exact M.toStarSubalgebra.smul_mem (add_mem ha hs) _
  · exact M.toStarSubalgebra.smul_mem (sub_mem ha hs) _
  · simp [IsSelfAdjoint, star_smul, add_comm]
  · rw [IsSelfAdjoint, star_smul, star_sub, star_star]
    have : star (-(Complex.I / 2)) = Complex.I / 2 := by
      simp [Complex.ext_iff]; norm_num
    rw [this]
    rw [show (a - star a) = -(star a - a) by abel, smul_neg, ← neg_smul]
    ring_nf
  · rw [smul_smul]
    have : Complex.I * -(Complex.I / 2) = 1/2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this]
    module


lemma mem_K_of_sa (M : VonNeumannAlgebra H) (omega : H) (b : H →L[ℂ] H) (hb : b ∈ M)
    (hbs : IsSelfAdjoint b) : b omega ∈ closedSelfAdjointRealPart M omega :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨b, hb, hbs, rfl⟩)

lemma mem_iK (K : Submodule ℝ H) (y : H) (hy : y ∈ K) :
    Complex.I • y ∈ imaginaryRealPart K :=
  Submodule.mem_map.mpr ⟨y, hy, by simp⟩

lemma part_one (M : VonNeumannAlgebra H) (omega : H) (hM : IsCyclicFor M omega) :
    ((closedSelfAdjointRealPart M omega) ⊔
      imaginaryRealPart (closedSelfAdjointRealPart M omega)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  apply hM.mono
  rintro x ⟨a, ha, rfl⟩
  obtain ⟨b, c, hb, hc, hbs, hcs, rfl⟩ := sa_decomp M a ha
  have : (b + Complex.I • c) omega = b omega + Complex.I • c omega := by simp
  rw [this]
  exact Submodule.add_mem_sup (mem_K_of_sa M omega b hb hbs)
    (mem_iK _ _ (mem_K_of_sa M omega c hc hcs))

lemma im_inner_zero (M : VonNeumannAlgebra H) (omega : H) (a' : H →L[ℂ] H)
    (ha' : a' ∈ M.commutant) (ha's : IsSelfAdjoint a') :
    ∀ z ∈ closedSelfAdjointRealPart M omega, (inner ℂ (a' omega) z).im = 0 := by
  let f : H →L[ℝ] ℝ := Complex.imCLM.comp ((innerSL ℂ (a' omega)).restrictScalars ℝ)
  have hK : closedSelfAdjointRealPart M omega ≤ LinearMap.ker (f : H →ₗ[ℝ] ℝ) := by
    apply Submodule.topologicalClosure_minimal _ _ (f.isClosed_ker)
    rw [Submodule.span_le]
    rintro x ⟨b, hb, hbs, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    show (inner ℂ (a' omega) (b omega)).im = 0
    have hcomm : b * a' = a' * b := (VonNeumannAlgebra.mem_commutant_iff.mp ha') b hb
    have h1 : inner ℂ (a' omega) (b omega) = inner ℂ omega (a' (b omega)) :=
      ha's.isSymmetric omega (b omega)
    have h2 : inner ℂ (b omega) (a' omega) = inner ℂ omega (b (a' omega)) :=
      hbs.isSymmetric omega (a' omega)
    have h3 : b (a' omega) = a' (b omega) := by
      have := congrArg (fun T : H →L[ℂ] H => T omega) hcomm
      simpa using this
    have h4 : (starRingEnd ℂ) (inner ℂ (a' omega) (b omega)) = inner ℂ (a' omega) (b omega) := by
      rw [inner_conj_symm, h2, h3, h1]
    exact Complex.conj_eq_iff_im.mp h4
  intro z hz
  exact hK hz

lemma part_two (M : VonNeumannAlgebra H) (omega : H)
    (hCommutant : IsCyclicFor M.commutant omega) :
    (closedSelfAdjointRealPart M omega) ⊓
      imaginaryRealPart (closedSelfAdjointRealPart M omega) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro x ⟨hxK, hxiK⟩
  obtain ⟨y, hyK, hyx⟩ := Submodule.mem_map.mp hxiK
  have hxy : x = Complex.I • y := by rw [← hyx]; simp
  -- x is orthogonal to a' omega for self-adjoint a' in the commutant
  have hsa : ∀ a' : H →L[ℂ] H, a' ∈ M.commutant → IsSelfAdjoint a' →
      inner ℂ (a' omega) x = 0 := by
    intro a' ha' ha's
    have e1 := im_inner_zero M omega a' ha' ha's x hxK
    have e2 := im_inner_zero M omega a' ha' ha's y hyK
    rw [hxy, inner_smul_right] at e1 ⊢
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.zero_re]
      rw [e2]; ring
    · simp only [Complex.mul_im, Complex.I_re, Complex.I_im] at e1
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.zero_im]
      linarith
  have hall : ∀ a' : H →L[ℂ] H, a' ∈ M.commutant → inner ℂ (a' omega) x = 0 := by
    intro a' ha'
    obtain ⟨b, c, hb, hc, hbs, hcs, rfl⟩ := sa_decomp M.commutant a' ha'
    simp [hsa b hb hbs, hsa c hc hcs]
  have hclosed : IsClosed {y : H | inner ℂ y x = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : {y : H | ∃ a : H →L[ℂ] H, a ∈ M.commutant ∧ y = a omega} ⊆
      {y : H | inner ℂ y x = 0} := by
    rintro y ⟨a, ha, rfl⟩; exact hall a ha
  have huniv := hCommutant.closure_eq ▸ closure_minimal hsub hclosed
  have hxx : inner ℂ x x = 0 := huniv (Set.mem_univ x)
  exact inner_self_eq_zero.mp hxx

theorem solution (M : VonNeumannAlgebra H) (omega : H)
    (hM : IsCyclicFor M omega) (hCommutant : IsCyclicFor M.commutant omega) :
    ((closedSelfAdjointRealPart M omega) ⊔
      imaginaryRealPart (closedSelfAdjointRealPart M omega)).topologicalClosure = ⊤ ∧
    (closedSelfAdjointRealPart M omega) ⊓
      imaginaryRealPart (closedSelfAdjointRealPart M omega) = ⊥ :=
  ⟨part_one M omega hM, part_two M omega hCommutant⟩

end StandardRealPartSol
