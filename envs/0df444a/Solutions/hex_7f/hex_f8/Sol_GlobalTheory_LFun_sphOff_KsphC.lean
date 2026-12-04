-- Prove2me | solution 1 for GlobalTheory.LFun.sphOff_KsphC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T18:07:04.357668+00:00
-- url     : https://prove2.me/submissions/f003c09a-bba2-4f68-9ef9-7c84e51d25dc

import Mathlib
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsParamFunVIffIsSysParamDOfLevel
import Theorems.hex_c4.hex_1d.Thm_GlobalTheory_IdemSupport_exists_isPrimeIdem
import Theorems.hex_5e.hex_33.Thm_GlobalTheory_LFun_comp_finAdEquiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {J : Set (GA D V)} {χ : GA D V → ℂ} {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))}
variable {S : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {M : DSModel V S}
namespace GlobalTheory.LFun
theorem _root_.solution (V : HSp D) (Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))) :
    SphOff (KsphC V ∅) (fun _ => 1) Sb := fun P _ => by
  obtain ⟨e, f, h⟩ := GlobalTheory.IdemSupport.exists_isPrimeIdem (comp_finAdEquiv D) P
  exact ⟨e, f, h, fun _ _ => Iff.rfl, fun _ _ _ => rfl⟩
end GlobalTheory.LFun
