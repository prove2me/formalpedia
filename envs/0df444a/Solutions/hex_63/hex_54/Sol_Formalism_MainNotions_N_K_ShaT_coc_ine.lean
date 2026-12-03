-- Prove2me | solution 1 for Formalism.MainNotions.N.K.ShaT.coc_ine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:46:22.217184+00:00
-- url     : https://prove2.me/submissions/64c44026-8423-470f-b3fd-cadf0bb45040

import Definitions.hex_d3.hex_3f.Def_Formalism_AdmissibleDesigns_BlockTwistedCyclotomic
import Definitions.hex_68.hex_cb.Def_ReciprocityTheory_GaloisValuations_ArithOfA
import Definitions.hex_81.hex_6e.Def_Formalism_AdmissibleDesigns_CocZeroOfUnr
import Theorems.hex_67.hex_e2.Thm_Formalism_MainNotions_N_K_ShaT_coc_zero_of_unr
import Theorems.hex_1b.hex_68.Thm_Formalism_MainNotions_N_K_ShaT_qzE_NS
import Theorems.hex_b4.hex_e2.Thm_Formalism_MainNotions_N_K_ShaT_selZ_mem
import Theorems.hex_2d.hex_cd.Thm_Formalism_MainNotions_N_K_ShaT_mem_SS_iff
import Theorems.hex_a0.hex_b0.Thm_Formalism_MainNotions_N_K_ShaT_ine_le_NS
import Theorems.hex_78.hex_9d.Thm_Formalism_MainNotions_N_K_plOf_idx
import Theorems.hex_91.hex_9d.Thm_Formalism_MainNotions_N_K_q_mem_plSet
import Theorems.hex_15.hex_9b.Thm_ReciprocityTheory_Gal_Ine_le_Dec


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
theorem _root_.solution (c : coZ1s (qzE i e)) (hx : Submodule.Quotient.mk c ∈ selZ i dc e)
    (v : HeightOneSpectrum (𝓞 D.host.E)) (hv : v ∉ SS i) :
    ∀ g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), (c : GE D.nd → Formalism.GaloisCohomology.QZ (D.nd.l i)) g = 0 := by
  obtain ⟨-, hIo, hIS, hP⟩ := selZ_mem i dc e hx
  have htriv : ∀ g ∈ Ine (F := D.host.E) (D.nd.plOm.1 v), ∀ m, qzE i e g m = m :=
    fun g hg => qzE_NS i e (ine_le_NS i hv hg)
  by_cases hS : v ∈ D.nd.S i
  · exact coc_zero_of_unr _ c _ htriv (hIS ⟨v, hS⟩)
  by_cases hQ : v ∈ D.nd.Q i
  · have hvP : v ∈ plSet i dc := q_mem_plSet i dc hQ
    have hAw : Aw i dc (idx i dc v) = D.nd.plOm.1 v := by unfold Aw; rw [plOf_idx i dc hvP]
    have hwq : idx i dc v ∈ qsN i dc := Finset.mem_image_of_mem _ hQ
    have hwP : idx i dc v ∈ Pall i dc := Finset.mem_union_left _ (Finset.mem_union_right _ hwq)
    have h1 := hP _ hwP
    unfold Fsha at h1
    rw [if_pos hwq] at h1
    intro g hg
    have hgD : g ∈ decs D.host.E (Aw i dc) (idx i dc v) := by
      show g ∈ (Aw i dc (idx i dc v)).decompositionSubgroup D.host.E
      rw [hAw]; exact Ine_le_Dec _ hg
    have hgI : (⟨g, hgD⟩ : decs D.host.E (Aw i dc) (idx i dc v)) ∈ I i dc (idx i dc v) := by
      show (⟨g, hgD⟩ : decs D.host.E (Aw i dc) (idx i dc v)) ∈
        (Ine (F := D.host.E) (Aw i dc (idx i dc v))).subgroupOf (decs D.host.E (Aw i dc) (idx i dc v))
      rw [Subgroup.mem_subgroupOf]
      show g ∈ Ine (F := D.host.E) (Aw i dc (idx i dc v))
      rw [hAw]; exact hg
    refine coc_zero_of_unr (resRep (qzE i e) (decs D.host.E (Aw i dc) (idx i dc v)))
      (NG.restrictCocycles1 _ _ c) (I i dc (idx i dc v)) ?_ h1 ⟨g, hgD⟩ hgI
    intro g' hg' m
    have hg'' : (g' : GE D.nd) ∈ Ine (F := D.host.E) (D.nd.plOm.1 v) := by
      have := (Subgroup.mem_subgroupOf).1 hg'
      rw [hAw] at this
      exact this
    exact htriv _ hg'' m
  · have hl : v ∉ placesOver D.host.E (D.nd.l i) := fun h => hv ((mem_SS_iff i v).2 h)
    exact coc_zero_of_unr _ c _ htriv (hIo ⟨v, hl, hS, hQ⟩)
end Formalism.MainNotions.N.K.ShaT
