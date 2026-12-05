-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.BwLat.mem_localization_delAtr_fn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:48:21.23516+00:00
-- url     : https://prove2.me/submissions/4b2bfeb6-e4c9-40ed-aa23-42b8159b0e55

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_69.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGen
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Theorems.hex_a6.hex_5f.Thm_Formalism_L2_Col_evFr_actP
import Theorems.hex_26.hex_c4.Thm_Formalism_L2_Col_evFr_injective
import Theorems.hex_a1.hex_f3.Thm_Formalism_L2_DIV_bc_isBasisAt
import Theorems.hex_a5.hex_a7.Thm_Formalism_L2_DIV_pb_isBasisAt_dualFr
import Theorems.hex_11.hex_ff.Thm_Formalism_L2_DIV_tauLatLattice
import Theorems.hex_a5.hex_26.Thm_GlobalTheory_LvT_Built_ValLat_mem_localization_delAtr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.BwLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.LvT.Built.ValLat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
theorem solution (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n) (w : HeightOneSpectrum (𝓞 K))
    {L : Submodule (𝓞 E) (Fin n → E)} (hL : Submodule.IsLattice E L) (B : ι → GL (Fin n) E)
    (hB : ∀ τ, IsBasisAt (bcBelow (emb τ) w) L (B τ)) (F : Formalism.L2.DIV.VV K lam) :
    F ∈ localization₂ w.asIdeal (delAtr emb lam L) ↔ ∃ z ∈ localization₂ w.asIdeal (delStd K lam),
      evV emb 1 lam σ F = fnOf _ (shiftOf lam)
        (fun τ => atInf (embAt σ emb) (((B τ)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ) (MvPolynomial.map σ z) := by
  rw [mem_localization_delAtr emb lam w hL (fun τ => inside₂ K n (Formalism.UG.bc (emb τ) (B τ))) (fun τ =>
    pb_isBasisAt_dualFr w _ (tauLatLattice E K ι n emb τ L hL).fg _ (bc_isBasisAt (emb τ) w (hB τ)))]
  refine exists_congr fun z => and_congr_right fun _ => ?_
  have h := evFr_actP (gramC (1 : Matrix (Fin n) (Fin n) E) (embAt σ emb)) σ lam
    (fun τ => inside₂ K n (Formalism.UG.bc (emb τ) (B τ))) z
  have e : (fun τ => (((inside₂ K n (Formalism.UG.bc (emb τ) (B τ)) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ) =
      fun τ => atInf (embAt σ emb) (((B τ)⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) τ := by
    funext τ
    ext a b
    simp only [inside₂, atInf, embAt, Formalism.UG.bc, transpose_apply, map_apply, RingHom.comp_apply, ← map_inv]
    rfl
  rw [e] at h
  rw [← h]
  exact ⟨fun h' => by rw [← h']; rfl, fun h' => evFr_injective _ _ σ (stdFrC _) h'⟩
