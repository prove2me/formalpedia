-- Prove2me | solution 1 for Formalism.MainNotions.N.K.Sel.tieSel1_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:49:10.611158+00:00
-- url     : https://prove2.me/submissions/0f3f36bb-b189-41ed-9f99-1510b1ac6740

import Definitions.hex_5c.hex_d5.Def_Formalism_AdmissibleDesigns_HigherColumnInvariantsBound
import Definitions.hex_a6.hex_e2.Def_Formalism_AdmissibleDesigns_InertiaActsTrivially
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_db.hex_f4.Def_Formalism_AdmissibleDesigns_LengthSemilinear
import Theorems.hex_02.hex_bc.Thm_Formalism_MainNotions_N_K_Sel_injTie_of
import Theorems.hex_48.hex_e7.Thm_Formalism_MainNotions_N_K_Sel_unr_tie
import Theorems.hex_3e.hex_e2.Thm_Formalism_MainNotions_N_K_Sel_idx_mem_rows_cols
import Theorems.hex_7a.hex_cd.Thm_ReciprocityTheory_Gal_mem_Sel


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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K Formalism.MainNotions.N.K.Sel
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology Formalism.RepresentationBoundsCohomology.FIN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions Formalism.MainNotions.N
  Formalism.MainNotions.N.K Formalism.BasicNotions
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i) (ρ : D.nd.X i → (GE D.nd →* GL (Fin D.R.r) (D.nd.O i)))
  (π : D.nd.X i) {A T' : Type} [Ring A] [Algebra (D.nd.O i) A] [CommRing T'] [Algebra T' A]
  (M : Type) [AddCommGroup M] [Module A M] [Module (D.nd.O i) M] [SMulCommClass A (D.nd.O i) M]
  (r : GE D.nd →* A) (χ : GE D.nd →* T'ˣ)
  (φ : M ≃ₗ[D.nd.O i] KOG (D.nd.O i) D.R.r)
  (hφ : ∀ g m, φ (uRep (D.nd.O i) (M := M) r χ g m) = Br.WKO i ρ π g (φ m))
namespace Formalism.MainNotions.N.K.Sel
theorem _root_.solution
    (F : ∀ w, Submodule (D.nd.O i) (H1z (resRep (uRep (D.nd.O i) (M := M) r χ) (decs D.host.E (Aw i dc) w))))
    (hBk : BkAt i dc ρ π M r χ φ hφ F) :
    TieSel1 i ρ π M r χ (colIdx i dc) (decs D.host.E (Aw i dc)) (rowsN i dc) F (K.QS.Io i) := by
  refine injTie_of (uRep (D.nd.O i) (M := M) r χ) (Br.WKO i ρ π) φ hφ ?_ ?_
  · intro x hx
    exact (Submodule.mem_inf.mp (Submodule.mem_inf.mp hx).1).1
  · intro y hy
    obtain ⟨hy1, hloc⟩ := Submodule.mem_inf.mp hy
    have hunr := (Submodule.mem_inf.mp hy1).2
    unfold Br.selPi Br.selG Formalism.GaloisCohomology.SelAll
    refine (ReciprocityTheory.Gal.mem_Sel _ _ _ _ _).2 fun v => ?_
    unfold Formalism.GaloisCohomology.bkCond
    split_ifs with h1 h2
    · have hw : v ∈ placesOver D.host.E (D.nd.l i) := h1
      have hm := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hloc (idx i dc v))
        (idx_mem_rows_cols i dc hw)
      have hb := hBk v hw y hm
      unfold Br.LlG
      rw [dif_pos hw]
      exact hb
    · exact Submodule.mem_top
    · have hS : v ∉ D.nd.S i := fun h => h2 (Or.inl h)
      have hQ : v ∉ D.nd.Q i := fun h => h2 (Or.inr h)
      let vo : K.QS.Vo i := ⟨v, h1, hS, hQ⟩
      have hu := (Submodule.mem_iInf _).1 hunr vo
      exact unr_tie (uRep (D.nd.O i) (M := M) r χ) (Br.WKO i ρ π) φ hφ y hu
end Formalism.MainNotions.N.K.Sel
