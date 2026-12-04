-- Prove2me | solution 1 for Formalism.IndefR.PHeisFC.exU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:30.790692+00:00
-- url     : https://prove2.me/submissions/6a32fe79-7bfd-4bee-a1b1-4cbab9cd37e2

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Theorems.hex_87.hex_34.Thm_Formalism_IndefR_PHeisFC_Phi_add
import Theorems.hex_5f.hex_67.Thm_Formalism_IndefR_PHeisFC_Phi_rat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_22.hex_fc.Thm_Formalism_IndefR_PHeisFC_ad_exU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable {D : D7}
namespace Formalism.IndefR.PHeisFC
theorem _root_.solution (V W : HSp D) (x : WA V W) : ∃! g : ratL V W, g +ᵥ x ∈ FD V W := by
  classical
  choose q hq using fun i j k => PHeisFC.ad_exU (F := D.host.F) (Phi V W x i j k)
  let b := Module.finBasis D.host.F D.host.E
  let e : Matrix (Fin V.rank) (Fin W.rank) D.host.E := fun i j => b.equivFun.symm (q i j)
  have hrep : ∀ i j k, b.repr (e i j) k = q i j k := by
    intro i j k
    rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]

  have hshift : ∀ (e' : Matrix (Fin V.rank) (Fin W.rank) D.host.E) i j k,
      Phi V W (e'.map (incA D) + x) i j k =
        algebraMap D.host.F (AF D.host.F) (b.repr (e' i j) k) + Phi V W x i j k := by
    intro e' i j k
    rw [Phi_add, Phi_rat]
  refine ⟨⟨e.map (incA D), ⟨e, rfl⟩⟩, ?_, ?_⟩
  · intro i j k
    show Phi V W (e.map (incA D) + x) i j k ∈ F0 D.host.F
    rw [hshift, hrep]
    exact (hq i j k).1
  · rintro ⟨g, e', rfl⟩ hg
    apply Subtype.ext
    show e'.map (incA D) = e.map (incA D)
    have he : e' = e := by
      ext i j
      refine b.ext_elem fun k => ?_
      rw [hrep]
      have h1 := hg i j k
      change Phi V W (e'.map (incA D) + x) i j k ∈ F0 D.host.F at h1
      rw [hshift] at h1
      exact (hq i j k).2 _ h1
    rw [he]
end Formalism.IndefR.PHeisFC
