-- Prove2me | solution 1 for CompanionTheory.L3H.op_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:59:05.812558+00:00
-- url     : https://prove2.me/submissions/65a33f2b-5273-42e3-a058-d9bea17fbfc1

import Definitions.hex_17.hex_b3.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_ExistsDenFin
import Definitions.hex_3a.hex_9b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeA
import Definitions.hex_3c.hex_ef.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_HeckeStdStatement
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_96.hex_0b.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_IntegralOfModule
import Theorems.hex_07.hex_33.Thm_CompanionTheory_L3H_emb_mem_J
import Theorems.hex_53.hex_c4.Thm_CompanionTheory_L3H_inv_of_mem
import Theorems.hex_91.hex_3e.Thm_CompanionTheory_L3H_comm_KL
import Theorems.hex_5e.hex_27.Thm_CompanionTheory_L3H_dosetInd_mem
import Theorems.hex_d1.hex_8b.Thm_CompanionTheory_HeckeA_op_conj
import Theorems.hex_df.hex_b4.Thm_CompanionTheory_Split_conj_emb
import Theorems.hex_ba.hex_d6.Thm_CompanionTheory_Split_normaliser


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
theorem _root_.solution (hJ : NG.HypOutside J χ B) (hs : s.v ∉ B) (hϖ : ∃ ϖ : s.v.adicCompletion L⁺, Valued.v ϖ = WithZero.exp (-1 : ℤ))
    {f : Formalism.AUTREP.GAf L n → W} (hf : f ∈ NG.TypeSp ρ J χ) (d : GL (Fin n) (s.v.adicCompletion L⁺)) (κ : J) (g) :
    op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d) f (g * κ) = ((χ κ : ℂˣ) : ℂ) • op (emb s n) (KL s n) (dosetInd ℂ (KL s n) d) f g := by
  obtain ⟨ϖ, hϖ⟩ := hϖ
  have hk : ∀ k ∈ KL s n, s.loc n κ * k * (s.loc n κ)⁻¹ ∈ KL s n := fun k hk => by
    refine (emb_mem_J hJ hs _).1 ?_
    rw [← conj_emb]
    exact J.mul_mem (J.mul_mem κ.2 ((emb_mem_J hJ hs k).2 hk)) (J.inv_mem κ.2)
  obtain ⟨u, hu, hcu⟩ := normaliser s hϖ _ hk
  exact op_conj (emb s n) (dosetInd_mem s d).1 (inv_of_mem hJ hs hf) hu (fun h => by rw [conj_emb, hcu])
    (fun g => congrFun (hf.2 κ) g) (comm_KL s) (dosetInd_mem s d) g
end CompanionTheory.L3H
