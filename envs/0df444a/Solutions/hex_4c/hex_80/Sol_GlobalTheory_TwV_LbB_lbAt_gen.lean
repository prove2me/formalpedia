-- Prove2me | solution 1 for GlobalTheory.TwV.LbB.lbAt_gen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:27:51.03199+00:00
-- url     : https://prove2.me/submissions/35ec42a6-9344-4ab7-b2d3-22d769d2beb5

import Mathlib
import Definitions.hex_3e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSpBot
import Definitions.hex_2d.hex_9e.Def_Formalism_LocalToGlobal_GroupLattices_LevelCharts_SplitIntPI
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_1e.hex_6b.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_PtStep0
import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
import Definitions.hex_6c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MulVecMemColSpan
import Theorems.hex_2a.hex_e5.Thm_GlobalTheory_TwV_LbB_fst_mem_span
import Theorems.hex_39.hex_af.Thm_GlobalTheory_TwV_LbB_intB_add
import Theorems.hex_13.hex_6a.Thm_GlobalTheory_TwV_LbB_intB_smul
import Theorems.hex_b8.hex_8d.Thm_GlobalTheory_TwV_LbB_intB_zero
import Theorems.hex_b5.hex_7f.Thm_GlobalTheory_TwV_LbB_mulVec_inv_mulVec
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TwV_LbB_mulVec_mem_colSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.UG Formalism.L2.PairingIndexBounds.F
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.LbB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {p n : ℕ} {G : GAtP p}
set_option maxHeartbeats 400000
theorem solution (A : LocAt F E n G) (hW : LocInt A)
    (hAlg : ∀ v (a : (A.pl v).1.adicCompletion F), A.spl v ((1 : E) ⊗ₜ[F] a) = (a, a))
    (Lb : Submodule (𝓞 E) (Fin n → E)) (hfr : FrAtB A Lb) (v : Fin G.P.nV) :
    Submodule.span (G.P.W v) ((fun x : Fin n → E => fun k => A.iw v (x k)) '' (Lb : Set (Fin n → E))) =
      colSpan (G.P.W v) ((bc (A.iw v) A.B : GL (Fin n) (G.P.Qq v)) : Matrix (Fin n) (Fin n) (G.P.Qq v)) := by
  set fr : GL (Fin n) ((A.pl v).1.adicCompletion F) := bc (A.phE v) A.B with hfrdef
  have hM : ((bc (A.iw v) A.B : GL (Fin n) (G.P.Qq v)) : Matrix (Fin n) (Fin n) (G.P.Qq v)) =
      (fr : Matrix (Fin n) (Fin n) _).map ((A.eQ v).symm : (A.pl v).1.adicCompletion F →+* G.P.Qq v) := by
    ext a b; rfl

  have h1 : ∀ t ∈ Submodule.span (G.P.W v) ((fun x : Fin n → E => fun k => A.iw v (x k)) '' (Lb : Set (Fin n → E))), IntB A v t := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      have hloc : (fun k => inclE (F := F) ((A.pl v).1.adicCompletion F) (y k)) ∈ Formalism.L2.Herm.locL (A.pl v).1 Lb :=
        Submodule.subset_span ⟨y, hy, rfl⟩
      have := (hfr v (fun k => A.eQ v (A.iw v (y k)))).1 ⟨_, hloc, fun a => by
        show (A.ph v) (inclE (F := F) ((A.pl v).1.adicCompletion F) (y a)) = A.eQ v ((A.eQ v).symm (A.phE v (y a)))
        rw [RingEquiv.apply_symm_apply]
        rfl⟩
      exact this
    | zero => exact intB_zero A v
    | add x y _ _ hx hy => exact intB_add A v x y hx hy
    | smul c x _ hx => exact intB_smul A hW v c x hx

  have h2 : ∀ t, IntB A v t → ∃ r : Fin n → G.P.W v,
      t = ((fr : Matrix (Fin n) (Fin n) _).map ((A.eQ v).symm : (A.pl v).1.adicCompletion F →+* G.P.Qq v)) *ᵥ
        (fun c => algebraMap (G.P.W v) (G.P.Qq v) (r c)) := by
    intro t ht
    choose r hr using fun c => (hW v ((A.eQ v).symm ((((fr⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ
      (fun k => A.eQ v (t k))) c))).2 (by rw [RingEquiv.apply_symm_apply]; exact ht c)
    refine ⟨r, ?_⟩
    have e1 : (fun c => algebraMap (G.P.W v) (G.P.Qq v) (r c)) =
        fun c => (A.eQ v).symm ((((fr⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ (fun k => A.eQ v (t k))) c) := by
      funext c; exact hr c
    rw [e1]
    funext i
    have e2 := RingHom.map_mulVec ((A.eQ v).symm : (A.pl v).1.adicCompletion F →+* G.P.Qq v) (fr : Matrix (Fin n) (Fin n) _)
      (((fr⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *ᵥ (fun k => A.eQ v (t k))) i
    rw [mulVec_inv_mulVec] at e2
    exact (RingEquiv.symm_apply_apply (A.eQ v) (t i)).symm.trans e2

  have h3 : ∀ t, IntB A v t →
      t ∈ Submodule.span (G.P.W v) ((fun x : Fin n → E => fun k => A.iw v (x k)) '' (Lb : Set (Fin n → E))) := by
    intro t ht
    obtain ⟨x, hx, hxa⟩ := (hfr v (fun k => A.eQ v (t k))).2 ht
    have h4 := fst_mem_span A hW hAlg v Lb x hx
    have e3 : (fun a => (A.eQ v).symm ((A.spl v (x a)).1)) = t := by
      funext a; rw [hxa a]; exact RingEquiv.symm_apply_apply _ _
    rw [e3] at h4
    exact h4
  apply le_antisymm
  · intro t ht
    obtain ⟨r, rfl⟩ := h2 t (h1 t ht)
    rw [hM]
    exact mulVec_mem_colSpan _ r
  · unfold colSpan
    rw [Submodule.span_le]
    rintro _ ⟨c, rfl⟩
    apply h3
    intro a
    have hcol : (fun k => A.eQ v ((((bc (A.iw v) A.B : GL (Fin n) (G.P.Qq v)) : Matrix (Fin n) (Fin n) (G.P.Qq v))) k c)) =
        fun k => (fr : Matrix (Fin n) (Fin n) _) k c := by
      funext k; rw [hM, Matrix.map_apply]; exact RingEquiv.apply_symm_apply _ _
    show ((((fr⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _)) *ᵥ
      (fun k => A.eQ v ((((bc (A.iw v) A.B : GL (Fin n) (G.P.Qq v)) : Matrix (Fin n) (Fin n) (G.P.Qq v))) k c))) a ∈ _
    rw [hcol]
    have e4 : (((fr⁻¹ : GL (Fin n) ((A.pl v).1.adicCompletion F)) : Matrix (Fin n) (Fin n) ((A.pl v).1.adicCompletion F)) *ᵥ
        fun k => (fr : Matrix (Fin n) (Fin n) ((A.pl v).1.adicCompletion F)) k c) a =
        ((((fr⁻¹ : GL (Fin n) ((A.pl v).1.adicCompletion F)) : Matrix (Fin n) (Fin n) ((A.pl v).1.adicCompletion F)) *
          (fr : Matrix (Fin n) (Fin n) ((A.pl v).1.adicCompletion F)) : Matrix (Fin n) (Fin n) ((A.pl v).1.adicCompletion F)) a c) := by
      simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct]
    rw [e4, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
