-- Prove2me | solution 1 for Formalism.MainNotions.N.KBKa.exists_cocycle_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:45:27.481152+00:00
-- url     : https://prove2.me/submissions/327a7da5-efd8-4d96-81b2-24dc87ed8d4a

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
import Theorems.hex_b3.hex_40.Thm_Formalism_MainNotions_N_KBKa_cont_iff
import Theorems.hex_ed.hex_ce.Thm_Formalism_MainNotions_N_KBKa_symm_iota
import Theorems.hex_20.hex_cf.Thm_P2M_Formalism_MainNotions_N_KBKa_symm_iota__d868531f0531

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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)]
  [ContinuousSMul O (FractionRing O)]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)
  {G : Type} [Group G] [TopologicalSpace G] (ι : G →* Γ)
  {V : Type} [AddCommGroup V] [Module O V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]
namespace Formalism.MainNotions.N.KBKa
theorem _root_.solution (ρ : Representation O Γ V) (htop : TopMatch e V) (h : G ≃ₜ Γ)
    (hh : ∀ g, h g = ι g) (b : G → TrV e V) (hb : b ∈ continuousCocycles (repL e ρ ι)) :
    ∃ d : Z1 ρ, ∀ g, ofV e (d.1 (ι g)) = b g := by
  have hb' : Continuous b ∧ ∀ g g', b (g * g') = b g + repL e ρ ι g (b g') := hb
  refine ⟨⟨fun γ => toV e (b (h.symm γ)), (cont_iff e htop _).1 (hb'.1.comp h.symm.continuous),
    fun γ δ => ?_⟩, fun g => ?_⟩
  · have hm : h.symm (γ * δ) = h.symm γ * h.symm δ := by
      apply h.injective
      rw [h.apply_symm_apply, hh, map_mul, symm_iota ι h hh, symm_iota ι h hh]
    show toV e (b (h.symm (γ * δ))) = toV e (b (h.symm γ)) + ρ γ (toV e (b (h.symm δ)))
    rw [hm, hb'.2]
    show toV e (b (h.symm γ)) + ρ (ι (h.symm γ)) (toV e (b (h.symm δ))) = _
    rw [symm_iota ι h hh]
  · show b (h.symm (ι g)) = b g
    rw [symm_iota' ι h hh]
end Formalism.MainNotions.N.KBKa
