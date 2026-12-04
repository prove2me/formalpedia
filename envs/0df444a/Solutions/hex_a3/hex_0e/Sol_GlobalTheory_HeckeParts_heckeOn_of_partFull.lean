-- Prove2me | solution 1 for GlobalTheory.HeckeParts.heckeOn_of_partFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:22:21.07248+00:00
-- url     : https://prove2.me/submissions/709101d3-cec2-4ace-8467-e2fad89c39e3

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_33.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisedDualSystem
import Definitions.hex_f0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotentsStatement
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_ce.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlacesStatement
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEltInvDivAtSplitLab
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Theorems.hex_d9.hex_de.Thm_GlobalTheory_HeckeParts_sum_eq_of_isDC
import Theorems.hex_c4.hex_c8.Thm_GlobalTheory_HeckeParts_splitLab_pairwise
import Theorems.hex_6d.hex_d6.Thm_GlobalTheory_HeckeParts_SphAt_full
import Theorems.hex_49.hex_90.Thm_GlobalTheory_HeckeParts_SphAt_isDC
import Theorems.hex_78.hex_55.Thm_GlobalTheory_HeckeParts_suppAt_inv
import Theorems.hex_5f.hex_dc.Thm_Formalism_IndefR_Mult_heckeLin_apply
import Theorems.hex_52.hex_72.Thm_Formalism_IndefR_Mult_mem_partFull
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cb.hex_aa.Thm_GlobalTheory_SplitHeckeLabel_splitLab_pairwise
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_SplitPlace_suppAt_inv
import Theorems.hex_63.hex_cf.Thm_GlobalTheory_T_involution_spherical_hecke_anti
import Theorems.hex_2a.hex_0f.Thm_GlobalTheory_heckeElt_inv_divAt_splitLab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta
open Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.L2.DIV Polynomial GlobalTheory.IndefiniteRowSideFullHecke.PolarisedDualSystem
open Formalism.IndefR.Bridge (IsDC SplitOff)
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeParts
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {P : HeightOneSpectrum (𝓞 D.host.E)} {e : Formalism.L2.Theta.AE D}
variable {S : D.what₂.Tau → SPar} {θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)} {M : DSModel V S}
  {Sb : Finset (HeightOneSpectrum (𝓞 D.host.F))} {c : Sys D}
namespace GlobalTheory.HeckeParts
theorem _root_.solution {J J₀ : Subgroup (GA D V)} {χ χ₀ : GA D V → ℂ} (h : SphAt J χ P) (h₀ : SphAt J₀ χ₀ P)
    (hS : OffS D Sb P) {T : MMap M} (hT : T ∈ partFull θ M (J : Set (GA D V)) χ Sb c)
    (hinv : ∀ v, ∀ k ∈ J₀, ∀ g, T v (g * k) = T v g) {k : ℕ} (hk : k ≤ V.rank) {α : GA D V} (hα : IsHeckeAt V P k α)
    {R : Finset (GA D V)} (hR : IsDC J₀ α⁻¹ R) : heckeOn M R T = c P (splitLab V.rank k) • T := by
  obtain ⟨e, ϖ, he, h1, h2, hα⟩ := hα
  obtain ⟨-, hrep, -⟩ := GlobalTheory.T.involution_spherical_hecke_anti V P e he
  have hi := suppAt_inv he hα.2.1
  obtain ⟨R', hR', hc⟩ := hrep α⁻¹ hi
  have hfull := h.full he hS h1 h2 (splitLab_pairwise _ k) hi (GlobalTheory.heckeElt_inv_divAt_splitLab V P e ϖ k α he h1 h2 hk hα) hR' hc
  have := ((mem_partFull θ M _ χ Sb c T).1 hT).2 P _ R' hfull
  ext v g
  have e1 := congrFun (this v) g
  rw [heckeLin_apply] at e1
  show heckeLin V R (T v) g = _
  rw [heckeLin_apply, sum_eq_of_isDC hR (h₀.isDC he hi hR' hc) (T v) (hinv v) g, e1]
  rfl
end GlobalTheory.HeckeParts
