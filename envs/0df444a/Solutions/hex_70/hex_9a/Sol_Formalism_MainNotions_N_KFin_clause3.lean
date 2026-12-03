-- Prove2me | solution 1 for Formalism.MainNotions.N.KFin.clause3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:45:42.707661+00:00
-- url     : https://prove2.me/submissions/629ae3b3-5829-45ac-8bbe-227257e0b5e0

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_c1.hex_3a.Def_Formalism_AdmissibleDesigns_MemImageOfTensorSum
import Theorems.hex_3e.hex_07.Thm_Formalism_MainNotions_N_KFin_mem_image_of_tensor_sum
import Theorems.hex_55.hex_52.Thm_Formalism_MainNotions_N_KFin_kapG_fin
import Theorems.hex_d9.hex_3b.Thm_Formalism_MainNotions_N_KFin_tensM_mk
import Theorems.hex_bc.hex_bd.Thm_P2M_Formalism_MainNotions_N_KFin___mem_05c5bea127b2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KFin
open Formalism.NG
open Formalism.MainNotions Formalism.MainNotions.N Formalism.RepresentationBoundsCohomology.SF NumberField IsDedekindDomain
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData)
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
variable (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
namespace Formalism.MainNotions.N.KFin
theorem _root_.solution (l : K.Col i dc) (z : coZ1s (ρM i dc Dd l)) (x : Fin (jr i dc ρ π (K.colIdx i dc l)) → KO (D.nd.O i))
    (hz : ∀ g : ↥(Γc i dc l), (z : ↥(Γc i dc l) → blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk 0) g =
      ∑ a, tensr i Dd (κ i dc Dd ρ π l a g) (x a)) :
    Submodule.mkQ _ z ∈ KHf.F0col i dc (K.colIdx i dc l) (ρV i dc Dd l) (ρM i dc Dd l) (qVr i Dd) := by
  have hκ : ∀ a, (fun g : ↥(Γc i dc l) => iLr i Dd (κ i dc Dd ρ π l a g)) ∈ Zf i dc Dd l := by
    intro a
    have e : (fun g : ↥(Γc i dc l) => iLr i Dd (κ i dc Dd ρ π l a g)) =
        fun g => iLr i Dd ((κz i dc Dd ρ π l a : ↥(Γc i dc l) → Lr i Dd) g) := by
      funext g
      rw [κ_mem]
    rw [e]
    exact kapG_fin _ _ _ _ a
  exact mem_image_of_tensor_sum (ρM i dc Dd l) (iLr i Dd) (qVr i Dd) (Zf i dc Dd l) (tensr i Dd)
    (fun v x => tensM_mk _ _ _ v x) (fun a g => κ i dc Dd ρ π l a g) hκ z x hz
end Formalism.MainNotions.N.KFin
