-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.DddTriv.exists_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:13.40885+00:00
-- url     : https://prove2.me/submissions/9a31079b-8b87-4820-88a6-b2b6faac184c

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeVectorBundleStatement
import Definitions.hex_ed.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DetFromColsFrameChange
import Definitions.hex_a0.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FromRowsMulFromColsSplit
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_a2.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AlternatingMapSumSmulEqDetSmul
import Definitions.hex_d4.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeLineLatticeTrivialMod
import Theorems.hex_f9.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_split_matrix
import Theorems.hex_29.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_Flat_DddTriv_CongM_transpose
import Theorems.hex_8d.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_EigSplit_exists_open_forall_mem_regAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat Matrix
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
theorem _root_.solution {A B : Lat ξ E} {ϖ : Ω} {N p q : ℕ} {V V' : Submodule Ω E}
    {J J' : Cpt ξ → (E →ₗ[Ω] (Fin N → Ω))} (hA : A.IsVB p V) (hB : B.IsVB q V') {x : Cpt ξ} (hx : ¬ unitAt ξ x ϖ)
    {U₀ : X.Opens} (hU₀ : x.1 ∈ U₀)
    (H : ∀ y : Cpt ξ, y.1 ∈ U₀ → ¬ unitAt ξ y ϖ → SplitModAt A ϖ J x y ∧ SplitModAt B ϖ J' x y ∧
      ∀ w ∈ A y, ∀ w' ∈ B y, dotProduct (J x w) (J' x w') / ϖ ∈ regAt ξ y) :
    ∃ (v : Fin p → E) (w : Fin q → E) (T : Matrix (Fin N) (Fin q) Ω) (U : X.Opens), x.1 ∈ U ∧
      ∀ y : Cpt ξ, y.1 ∈ U → ¬ unitAt ξ y ϖ → Loc A B ϖ J J' x v w T y := by
  obtain ⟨U₁, hU₁, v, -, hv⟩ := hA x trivial
  obtain ⟨U₂, hU₂, w, -, hw⟩ := hB x trivial
  obtain ⟨-, ⟨-, Rm, hR1, hR2⟩, -⟩ := H x hU₀ hx
  have hfb := hw x trivial hU₂
  obtain ⟨P, hP, hPc⟩ := split_matrix (B x) hfb.1 hfb.2 (J' x) Rm hR1 hR2
  have hc := hPc.transpose
  rw [Matrix.transpose_mul, Matrix.transpose_one] at hc
  choose c hc1 hc2 using hc
  obtain ⟨U₃, hU₃, hreg⟩ := EigSplit.exists_open_forall_mem_regAt x
    (Sum.elim (fun ij : Fin N × Fin q => Pᵀ ij.1 ij.2) (fun ij : Fin q × Fin q => c ij.1 ij.2))
    (by rintro (⟨i, j⟩ | ⟨i, j⟩)
        · exact hP j i
        · exact hc1 i j)
  refine ⟨v, w, Pᵀ, U₀ ⊓ U₁ ⊓ U₂ ⊓ U₃, ⟨⟨⟨hU₀, hU₁⟩, hU₂⟩, hU₃⟩, ?_⟩
  rintro y ⟨⟨⟨hy₀, hy₁⟩, hy₂⟩, hy₃⟩ hy
  obtain ⟨s1, s2, s3⟩ := H y hy₀ hy
  exact ⟨hv y trivial hy₁, hw y trivial hy₂, s1, s2, s3, fun i j => hreg y hy₃ (Sum.inl (i, j)),
    fun i j => ⟨c i j, hreg y hy₃ (Sum.inr (i, j)), hc2 i j⟩⟩
end GlobalTheory.CompanionTheory.Ar.Flat.DddTriv
