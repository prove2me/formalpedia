-- Prove2me | solution 1 for CompanionTheory.L3H.inv_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:39:56.800485+00:00
-- url     : https://prove2.me/submissions/22886bc3-86d0-4b47-9f1f-0ff632304a98

import Definitions.hex_17.hex_b3.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsDenFin
import Definitions.hex_3a.hex_9b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeA
import Definitions.hex_3c.hex_ef.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeStdStatement
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_96.hex_0b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_IntegralOfModule
import Theorems.hex_07.hex_33.Thm_CompanionTheory_L3H_emb_mem_J
import Theorems.hex_ca.hex_6a.Thm_CompanionTheory_L3H_chi_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.UG Formalism.L2 CompanionTheory.Split CompanionTheory.HeckeA
noncomputable section
open CompanionTheory CompanionTheory.L3H
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
local notation3 "L⁺" => maximalRealSubfield L
variable {ρ : Representation ℂ (GQ L n) W} {J : Subgroup (Formalism.AUTREP.GAf L n)} {χ : J →* ℂˣ}
  {B : Set (HeightOneSpectrum (𝓞 (maximalRealSubfield L)))} {s : SplitPlace L}
namespace CompanionTheory.L3H
theorem _root_.solution (hJ : NG.HypOutside J χ B) (hs : s.v ∉ B) {f : Formalism.AUTREP.GAf L n → W} (hf : f ∈ NG.TypeSp ρ J χ) :
    Inv (emb s n) (KL s n) f := fun g k hk => by
  have hm := (emb_mem_J hJ hs k).2 hk
  have h2 := congrFun (hf.2 ⟨_, hm⟩) g
  rw [chi_emb hJ hs hm, Units.val_one, one_smul] at h2
  exact h2
end CompanionTheory.L3H
