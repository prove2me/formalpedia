-- Prove2me | solution 1 for Formalism.MainNotions.N.KRowA.rowTieIn_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T19:14:55.949939+00:00
-- url     : https://prove2.me/submissions/7e42df8e-6e77-4896-8f14-f7293619051b

import Definitions.hex_6a.hex_ad.Def_Formalism_AdmissibleDesigns_RowLatticeFiniteFree
import Definitions.hex_04.hex_08.Def_Formalism_AdmissibleDesigns_UnramifiedInputOfAdmitted
import Definitions.hex_26.hex_53.Def_Formalism_AdmissibleDesigns_RowTieInOf
import Theorems.hex_e0.hex_bb.Thm_Formalism_MainNotions_N_KRowA_idempotent_part_finite_and_free
import Theorems.hex_ed.hex_d2.Thm_Formalism_MainNotions_N_KRowA_rowFin_S
import Theorems.hex_1a.hex_da.Thm_Formalism_MainNotions_N_KRowA_rowOrb_S
import Theorems.hex_dd.hex_bc.Thm_Formalism_MainNotions_N_KRowA_rowSub_S
import Theorems.hex_61.hex_82.Thm_Formalism_MainNotions_N_KRowA_rowSub_at
import Theorems.hex_b3.hex_ab.Thm_Formalism_MainNotions_N_KRowA_rowTop1_S


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core] [hH0Fin : Fact Formalism.MainNotions.N.K.H0.FinCore]
noncomputable section
open Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KRowA
open Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.RepresentationBoundsCohomology.BR Formalism.NG
open Formalism.RepresentationBoundsCohomology.ringDataObjects (RingData RingDef)
attribute [local instance 2000] K.Topo.fracTopology K.Topo.rTopology
open Formalism.MainNotions.N.K Formalism.MainNotions.N.K.St
variable {D : D7} (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i))) (π : D.nd.X i)
  (dc : TruncatedSeriesCountingIdentities.Decl D i) (g0 : GE D.nd) (eB e₁ s : D.nd.X i → MatN D.nd i)
  (Dd : RingData (D.nd.O i) (D.nd.X i) (Fin D.R.nV) (GE D.nd) D.R.t (RepresentationBoundsCohomology.blk D.R))
  [∀ k, SMulCommClass Dd.R' (D.nd.O i) (blockRestrictedRepresentationType (RepresentationBoundsCohomology.blk D.R) Dd.ρk k)]
  (hD : RingDef (D.nd.O i) (D.nd.T i) (RepresentationBoundsCohomology.repX D.nd r) π (chiU D.nd i 1) (epsU D.nd i) g0 eB e₁ s Dd)
  (hc : TruncatedSeriesCountingIdentities.FamilyContinuous (D := D) i r)
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace Formalism.MainNotions.N.KRowA
theorem _root_.solution
    (hMat : KRow.RowMat i dc (KLat.VT (O := D.nd.O i) (RepresentationBoundsCohomology.blk D.R)) (KLat.VT (O := D.nd.O i) (RepresentationBoundsCohomology.blk D.R))
      (DatS i r π dc g0 eB e₁ s Dd hD hc) ρ π)
    (hcob : ∀ n ∈ rowsN i dc, KHf.OrbC i dc (n := n) (DatS i r π dc g0 eB e₁ s Dd hD hc n).ρT') :
    StD.RowTieIn i r ρ π dc g0 eB e₁ s Dd hD hc := by
  refine ⟨?_, ?_, hMat, ?_, ?_, hcob⟩
  · first
    | exact rowSub_S (hc := hc) ..
    | exact rowSub_S ..
    | (have hD' := hD
       obtain ⟨-, -, -, -, -, -, hr', -, hsm, -, -, hχ, -⟩ := hD'
       have hFF := idempotent_part_finite_and_free (hD := hD) ..
       haveI := hFF.1
       haveI := hFF.2
       intro n _ hn
       exact rowSub_at (hr' := hr') (hsm := hsm) (hχ := hχ) (hn := hn) ..)
  · first
    | exact rowOrb_S (hc := hc) ..
    | exact rowOrb_S i r π dc g0 eB e₁ s Dd hD hc
  · first
    | exact rowTop1_S i dc r π g0 eB e₁ s Dd hD
    | exact rowTop1_S (dc := dc) (hD := hD)
    | exact fun n hn hn' c hcont => rowTop1_S (hD := hD) .. n hn hn' c hcont
  · first
    | exact rowFin_S ..
    | exact rowFin_S i r π dc g0 eB e₁ s Dd hD hc
end Formalism.MainNotions.N.KRowA
