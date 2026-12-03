-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.selZ_le_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:49:54.263348+00:00
-- url     : https://prove2.me/submissions/a4c04757-ccec-4cd0-9e76-49f6979d896f

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr
import Theorems.hex_35.hex_0f.Thm_Formalism_MainNotions_N_K_ShaT_coc_NS
import Theorems.hex_b4.hex_e2.Thm_Formalism_MainNotions_N_K_ShaT_selZ_mem
import Theorems.hex_63.hex_54.Thm_Formalism_MainNotions_N_K_ShaT_coc_ine
import Theorems.hex_e0.hex_b9.Thm_Formalism_MainNotions_N_K_ShaT_coc_loc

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
open Finset Classical Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.ShaT
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.MainNotions.N.K.QS Formalism.RepresentationBoundsCohomology.FIN Pointwise
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (e : ℕ)
namespace Formalism.MainNotions.N.K.ShaT
theorem _root_.solution : selZ i dc e ≤ (Formalism.GaloisCohomology.Sha (D.nd.ldat (D.nd.l i)) (e : ℤ)).map (infl i e) := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := (selZ_mem i dc e hx).1
  have hN := coc_NS i e c hc (fun v hv => coc_ine i dc e c hx v hv)
  refine ⟨Submodule.Quotient.mk (descendLocallyConstantCocycle i e c hN hc), ?_, ?_⟩
  · rw [Formalism.GaloisCohomology.Sha, Sha1, SetLike.mem_coe, Submodule.mem_iInf]
    intro v
    rw [LinearMap.mem_ker]
    obtain ⟨m, hm⟩ := coc_loc i dc e c hx v
    refine (Submodule.Quotient.mk_eq_zero _).2 ((mem_coboundaries1 _ _).2 ⟨m, fun h => ?_⟩)
    show descFun i e c (toGS D.nd.Om (SS i) h.1) =
      Formalism.GaloisCohomology.qzTw (D.nd.ldat (D.nd.l i)) (e : ℤ) (toGS D.nd.Om (SS i) h.1) m - m
    rw [descFun_toGS i e c hN, ← qzE_eq]
    exact hm h.1 h.2
  · show Submodule.Quotient.mk (inflZ i e (descendLocallyConstantCocycle i e c hN hc)) = Submodule.Quotient.mk c
    congr 1
    exact Subtype.ext (funext fun g => descFun_toGS i e c hN g)
end Formalism.MainNotions.N.K.ShaT
