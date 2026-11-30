-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QL.VolK.vol_GLint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:54:32.025885+00:00
-- url     : https://prove2.me/submissions/bf8fa7f1-1f66-403b-b79b-0d7b42acec6a

import Definitions.hex_55.hex_e3.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InstBorelGL
import Definitions.hex_7a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MatrixAdditiveHaarNormalizedStatement
import Definitions.hex_29.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasureUniformizerMultipleMatricesStatement
import Definitions.hex_80.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasureInvertibleIntegralMatrices
import Theorems.hex_b0.hex_27.Thm_GlobalTheory_CompanionTheory_QL_VolK_card_scaled
import Theorems.hex_d4.hex_cb.Thm_GlobalTheory_CompanionTheory_QL_VolK_red_of_mem
import Theorems.hex_d0.hex_88.Thm_GlobalTheory_CompanionTheory_QL_VolK_redM_eq_iff
import Theorems.hex_7a.hex_e4.Thm_GlobalTheory_CompanionTheory_QL_VolK_mem_Jset_iff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1c.hex_31.Thm_GlobalTheory_T_matrix_additive_haar_normalized
import Theorems.hex_82.hex_55.Thm_GlobalTheory_T_measure_uniformizer_multiple_matrices
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk



set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.QL
open scoped ComplexConjugate ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QL GlobalTheory.CompanionTheory.QL.VolK
namespace GlobalTheory.CompanionTheory.QL.VolK
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] {O : Subring F} {ϖ : F} {nrm : AbsoluteValue F ℝ} {q : ℕ}, LF O ϖ nrm q → ∀ r : ℕ, ∀ (dx : Measure (Matrix (Fin r) (Fin r) F)), dx.IsAddLeftInvariant → dx (intMat O r r) = 1 → MeasurableSet (Jset (GLint O r)) ∧ dx (Jset (GLint O r)) = ENNReal.ofReal (qE q 1 r) := by
  intro F _ _ _ _ _ _ O ϖ nrm q h r dx hinv hone
  obtain ⟨hBor, hIopen, -, -, -, -⟩ := GlobalTheory.T.matrix_additive_haar_normalized h r r
  have hP := GlobalTheory.T.measure_uniformizer_multiple_matrices h r r dx hinv hone
  have hlt := h.lt_one
  have hcard := h.card
  have hne := h.ne
  have hO := h.O_eq
  subst hO
  haveI := hBor
  have hϖ : ϖ ∈ 𝒪[F] := by
    have : ValuativeRel.valuation F ϖ < 1 := (hlt ϖ).2 ⟨1, one_mem _, by simp⟩
    exact this.le
  have hPI : ∀ {x : Matrix (Fin r) (Fin r) F}, x ∈ (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F)) →
      x ∈ intMat 𝒪[F] r r := by
    intro x hx i j
    obtain ⟨o, ho, e⟩ := hx i j
    rw [e]
    exact mul_mem hϖ ho
  have hPopen : IsOpen (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F)) := by
    have e : (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F))
        = (fun x : Matrix (Fin r) (Fin r) F => ϖ⁻¹ • x) ⁻¹' intMat 𝒪[F] r r := by
      ext x
      constructor
      · intro hx i j
        obtain ⟨o, ho, e⟩ := hx i j
        simpa [e, hne] using ho
      · intro hx i j
        refine ⟨_, hx i j, ?_⟩
        simp [hne]
    rw [e]
    exact hIopen.preimage (continuous_const_smul _)
  have hlift : ∀ g : GL (Fin r) 𝓀[F], ∃ L ∈ intMat 𝒪[F] r r,
      redM L = (g : Matrix (Fin r) (Fin r) 𝓀[F]) := by
    intro g
    choose a ha using fun i j => IsLocalRing.residue_surjective
      ((g : Matrix (Fin r) (Fin r) 𝓀[F]) i j)
    refine ⟨fun i j => (a i j : F), fun i j => (a i j).2, ?_⟩
    ext i j
    show red (a i j : F) = _
    rw [red_of_mem (a i j).2]
    exact ha i j
  choose L hLI hLr using hlift
  have hfib : ∀ (g : GL (Fin r) 𝓀[F]) (x : Matrix (Fin r) (Fin r) F),
      x ∈ (fun x => -L g + x) ⁻¹' (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F)) →
      x ∈ intMat 𝒪[F] r r ∧ redM x = (g : Matrix (Fin r) (Fin r) 𝓀[F]) := by
    intro g x hx
    have hx' : x - L g ∈ (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F)) := by
      have : -L g + x = x - L g := neg_add_eq_sub _ _
      simpa [this] using hx
    have hxI : x ∈ intMat 𝒪[F] r r := fun i j => by
      have h1 := add_mem (hPI hx' i j) (hLI g i j)
      simpa using h1
    exact ⟨hxI, ((redM_eq_iff hlt hxI (hLI g)).2 hx').trans (hLr g)⟩
  have hJ : Jset (GLint 𝒪[F] r)
      = ⋃ g : GL (Fin r) 𝓀[F], (fun x => -L g + x) ⁻¹' (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F)) := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      have hxI : x ∈ intMat 𝒪[F] r r := by
        obtain ⟨g, hg, rfl⟩ := hx
        exact hg.1
      obtain ⟨g, hg⟩ := (Matrix.isUnit_iff_isUnit_det _).2 ((mem_Jset_iff hxI).1 hx)
      refine ⟨g, ?_⟩
      have h1 : redM x = redM (L g) := by rw [hLr, hg]
      have h2 := (redM_eq_iff hlt hxI (hLI g)).1 h1
      have : -L g + x = x - L g := neg_add_eq_sub _ _
      simpa [this] using h2
    · rintro ⟨g, hg⟩
      obtain ⟨hxI, hx⟩ := hfib g x hg
      rw [mem_Jset_iff hxI, hx]
      exact (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit
  have hcont : ∀ g : GL (Fin r) 𝓀[F], Continuous fun x : Matrix (Fin r) (Fin r) F => -L g + x :=
    fun g => continuous_const.add continuous_id
  have hmeas : ∀ g : GL (Fin r) 𝓀[F], MeasurableSet
      ((fun x => -L g + x) ⁻¹' (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F))) :=
    fun g => (hPopen.preimage (hcont g)).measurableSet
  refine ⟨hJ ▸ MeasurableSet.iUnion hmeas, ?_⟩
  letI : Fintype 𝓀[F] := Fintype.ofFinite _
  letI : Fintype (GL (Fin r) 𝓀[F]) := Fintype.ofFinite _
  have hdisj : Pairwise (Function.onFun Disjoint fun g : GL (Fin r) 𝓀[F] =>
      (fun x => -L g + x) ⁻¹' (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F))) := by
    intro g g' hgg
    refine Set.disjoint_left.2 fun x hx hx' => hgg (Units.ext ?_)
    exact (hfib g x hx).2.symm.trans (hfib g' x hx').2
  have hq : 0 < q := by
    rw [hcard]
    exact Nat.card_pos
  have hGL : Fintype.card (GL (Fin r) 𝓀[F]) = ∏ i : Fin r, (q ^ r - q ^ (i : ℕ)) := by
    rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field, hcard, Nat.card_eq_fintype_card]
  rw [hJ, measure_iUnion hdisj hmeas, tsum_fintype]
  have hg : ∀ g : GL (Fin r) 𝓀[F], dx ((fun x => -L g + x) ⁻¹' (IIset 𝒪[F] ϖ : Set (Matrix (Fin r) (Fin r) F)))
      = ENNReal.ofReal ((q : ℝ) ^ (-((r * r : ℕ) : ℤ))) := fun g => by
    rw [measure_preimage_add dx (-L g), hP]
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← card_scaled q r hq, ← hGL, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
end GlobalTheory.CompanionTheory.QL.VolK
