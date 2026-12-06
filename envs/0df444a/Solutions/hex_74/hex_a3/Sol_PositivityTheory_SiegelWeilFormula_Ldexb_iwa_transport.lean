-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Ldexb.iwa_transport
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:48.820385+00:00
-- url     : https://prove2.me/submissions/2ffd771d-816c-47f5-8370-89d0fc15eb8d

import Definitions.hex_3f.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_InclusionFromRowsIdentityZero
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_da.hex_e0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_IncMInvmul
import Definitions.hex_2d.hex_92.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalUnitExistence_IwaTransport
import Theorems.hex_a2.hex_89.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_MU_gram
import Theorems.hex_85.hex_94.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_cj_inv
import Theorems.hex_88.hex_bb.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_cj_mul
import Theorems.hex_77.hex_a1.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_cj_val
import Theorems.hex_12.hex_e4.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_dg_arch
import Theorems.hex_26.hex_15.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_dg_entry
import Theorems.hex_db.hex_5d.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_dg_fin
import Theorems.hex_29.hex_25.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_gram_inv_smul
import Theorems.hex_66.hex_98.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_inFrame_cj
import Theorems.hex_49.hex_70.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_par_of
import Theorems.hex_aa.hex_93.Thm_PositivityTheory_SiegelWeilFormula_Ldexb_par_to
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ldexb
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n : ℕ}
theorem solution {B : Base F E} (hσ : ∀ z, σ (σ z) = z) {Y Y₀ : Spc F E n} {b b₀ : GL (Fin n ⊕ Fin n) E}
    {ε ε₀ : ℤˣ} (hb : IsFrame2 σ Y b) (hb₀ : IsFrame2 σ Y₀ b₀) (he : b.1ᵀ * dbl Y.J * b.1.map σ = Ald.jeps n ε)
    (he₀ : b₀.1ᵀ * dbl Y₀.J * b₀.1.map σ = Ald.jeps n ε₀) (r : (AE F E)ˣ)
    (hr : ((ε : ℤ) : AE F E) * cA σ (r : AE F E) = ((ε₀ : ℤ) : AE F E) * (r : AE F E))
    (hrf : ∀ v, compFin F E v (r : AE F E) ∈ intLoc F E v ∧ compFin F E v ((r⁻¹ : (AE F E)ˣ) : AE F E) ∈ intLoc F E v)
    (hri : ∀ w, ‖piInf (B.emb w) (r : AE F E)‖ = 1) {K₀ : Subgroup (G2 σ Y₀)} (hK₀ : IsStdK (σ := σ) (Y := Y₀) B b₀ K₀)
    (hI : ∀ x : G2 σ Y₀, ∃ p t, IsPar p t ∧ ∃ k ∈ K₀, x = p * k) {K : Subgroup (G2 σ Y)}
    (hK : IsStdK (σ := σ) (Y := Y) B b K) : ∀ x : G2 σ Y, ∃ p t, IsPar p t ∧ ∃ k ∈ K, x = p * k := by
  have hM := MU_gram (F := F) he he₀ r hr
  have hM' := gram_inv_smul (cA σ) (MU b b₀ r) r hM
  intro x
  let y : G2 σ Y₀ := cj (cA σ) (MU b b₀ r)⁻¹ ((r⁻¹ : (AE F E)ˣ) : AE F E) hM' x
  obtain ⟨p₀, t₀, hp₀, k₀, hk₀, hy⟩ := hI y
  have hx : x = cj (cA σ) (MU b b₀ r) (r : AE F E) hM y := Subtype.ext (by simp only [y, cj_val]; group)
  rw [hy, cj_mul] at hx
  obtain ⟨hpf, -⟩ := par_to hb₀ hp₀
  have hpf' : ParF b (cj (cA σ) (MU b b₀ r) (r : AE F E) hM p₀ : G2 σ Y) := by
    unfold ParF
    rw [inFrame_cj]
    ext i j
    have := congrFun (congrFun hpf i) j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply] at this ⊢
    rw [dg_entry, this, mul_zero, zero_mul]
  obtain ⟨t, ht, -⟩ := par_of hb hpf'
  refine ⟨_, t, ht, _, ?_, hx⟩
  obtain ⟨harch, hfin⟩ := (hK₀ k₀).1 hk₀
  refine (hK _).2 ⟨fun w => ?_, ?_⟩
  · rw [inFrame_cj]; exact dg_arch r _ (hri w) _ (harch w)
  · rintro k' (rfl | rfl) i j
    · rw [inFrame_cj]; exact dg_fin r hrf _ (hfin k₀ (Set.mem_insert _ _)) i j
    · rw [← cj_inv, inFrame_cj]; exact dg_fin r hrf _ (hfin k₀⁻¹ (Set.mem_insert_of_mem _ rfl)) i j
