-- Prove2me | solution 1 for PositivityTheory.Gud.Symm.Pf.cj_pr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:03:44.411369+00:00
-- url     : https://prove2.me/submissions/11d41b52-b88e-4255-a3df-04592a928f8f

import Mathlib
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_a7.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjDual
import Definitions.hex_22.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_ConjProd
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_80.hex_c7.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_PS_conj
import Theorems.hex_ab.hex_92.Thm_PositivityTheory_Gud_Symm_Pf_cj_mp
import Theorems.hex_e0.hex_52.Thm_PositivityTheory_Gud_Symm_Pf_cj_one
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_61.hex_68.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel
open PositivityTheory PositivityTheory.Gud PositivityTheory.Gud.Symm PositivityTheory.Gud.Symm.Pf
open PositivityTheory.RgGu.NR (ConjEquiv)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GlobalTheory.ProdFlatten

unseal GlobalTheory.ProdFlatten.pr
namespace PositivityTheory.Gud.Symm.Pf
theorem _root_.solution {h N : ℕ} (n : Fin h → ℕ) (c c' : ∀ a, IrrCl (GL (Fin (n a)) k)) (hd : ∑ j, n j = N)
    (hc : ∀ a, ConjEquiv (c a).rep.ρ (c' a).rep.ρ) : CjB (pr (fun a => ⟨n a, c a⟩) hd) (pr (fun a => ⟨n a, c' a⟩) hd) :=
  cj_mp n hd (fun a => one ⟨n a, c a⟩) (fun a => one ⟨n a, c' a⟩) fun a => cj_one (c a) (c' a) (hc a)
end PositivityTheory.Gud.Symm.Pf
