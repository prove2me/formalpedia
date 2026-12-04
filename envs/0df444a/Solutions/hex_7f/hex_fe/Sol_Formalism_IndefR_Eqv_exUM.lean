-- Prove2me | solution 1 for Formalism.IndefR.Eqv.exUM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:36:12.112111+00:00
-- url     : https://prove2.me/submissions/d9d13b24-9589-4005-bc00-48610c1b70f5

import Definitions.hex_a0.hex_ce.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_RedLem
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Definitions.hex_96.hex_b4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FDMSubCompact
import Theorems.hex_0b.hex_42.Thm_Formalism_IndefR_Eqv_PhiM_add
import Theorems.hex_18.hex_e5.Thm_Formalism_IndefR_Eqv_PhiM_rat
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_22.hex_fc.Thm_Formalism_IndefR_PHeisFC_ad_exU
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Formalism.IndefR.PHeisFC
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (m n : ℕ) (x : Mx D m n) : ∃! g : ratMx D m n, g +ᵥ x ∈ FDM D m n := by
  classical
  choose q hq using fun i j k => (ad_exU D.host.F (PhiM m n x i j k)).exists
  let b := Module.finBasis D.host.F D.host.E
  let e : Matrix (Fin m) (Fin n) D.host.E := fun i j => b.equivFun.symm (q i j)
  have hr : ∀ v k, b.repr (b.equivFun.symm v) k = v k := fun v k => by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  refine ⟨⟨_, ⟨e, rfl⟩⟩, ?_, ?_⟩
  · intro i j k
    show PhiM m n (e.map (incA D) + x) i j k ∈ F0 D.host.F
    rw [PhiM_add, PhiM_rat, show e i j = b.equivFun.symm (q i j) from rfl, hr]
    exact hq i j k
  · rintro ⟨g, e', rfl⟩ hg
    apply Subtype.ext
    show e'.map (incA D) = e.map (incA D)
    congr 1
    funext i j
    refine b.ext_elem fun k => ?_
    have h1 : algebraMap D.host.F (AF D.host.F) (b.repr (e' i j) k) + PhiM m n x i j k ∈ F0 D.host.F := by
      have := hg i j k
      have e2 : PhiM m n (e'.map (incA D) + x) i j k =
          algebraMap D.host.F (AF D.host.F) (b.repr (e' i j) k) + PhiM m n x i j k := by
        rw [PhiM_add, PhiM_rat]
      rw [← e2]; exact this
    have h2 := (ad_exU D.host.F (PhiM m n x i j k)).unique h1 (hq i j k)
    rw [h2, show e i j = b.equivFun.symm (q i j) from rfl, hr]
end Formalism.IndefR.Eqv
