-- Prove2me | solution 1 for GlobalTheory.HeckeGal.Model.infPow_diag_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:39:19.708619+00:00
-- url     : https://prove2.me/submissions/89a98a59-4670-4556-b6bd-4b8f102d9c68

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host
open GlobalTheory GlobalTheory.HeckeGal GlobalTheory.HeckeGal.Model
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HeckeGal.Model
theorem _root_.solution (n : (ℚ →+* ℂ) → ℤ) (k : ℚˣ) :
    infPow n (diagUnits ℚ k) = ((k : ℚ) : ℂ) ^ n (Rat.castHom ℂ) := by
  unfold infPow
  rw [Fintype.prod_unique]
  set w : InfinitePlace ℚ := default
  have hs : Subsingleton {i : w.Completion →+* ℂ // Continuous i} := by
    refine ⟨fun a b => Subtype.ext (DFunLike.coe_injective ?_)⟩
    have hd : DenseRange (algebraMap ℚ w.Completion) := by
      refine Dense.mono ?_ (InfinitePlace.Completion.denseRange_coe w)
      rintro _ ⟨a, rfl⟩
      exact ⟨WithAbs.equiv w.1 a, rfl⟩
    refine hd.equalizer a.2 b.2 ?_
    funext x
    exact DFunLike.congr_fun (Subsingleton.elim (a.1.comp (algebraMap ℚ _)) (b.1.comp (algebraMap ℚ _))) x
  let i0 : {i : w.Completion →+* ℂ // Continuous i} :=
    ⟨InfinitePlace.Completion.extensionEmbedding w, (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous⟩
  rw [finprod_eq_single _ i0 fun j hj => absurd (Subsingleton.elim j i0) hj,
    Subsingleton.elim (i0.1.comp (algebraMap ℚ w.Completion)) (Rat.castHom ℂ)]
  congr 1
  exact eq_ratCast (i0.1.comp (algebraMap ℚ w.Completion)) (k : ℚ)
end GlobalTheory.HeckeGal.Model
