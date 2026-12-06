-- Prove2me | solution 2 for GlobalTheory.NormOneUnit.prod_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:23:22.852121+00:00
-- url     : https://prove2.me/submissions/4896f56b-8738-4636-bf92-87bc881e9a1c

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_83.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfCongSet
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_46.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDivsOfMem
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_25.hex_44.Thm_GlobalTheory_NormOneUnit_under_eq_iff
import Theorems.hex_3b.hex_02.Thm_GlobalTheory_NormOneUnit_inf_mul_prod
import Theorems.hex_8f.hex_f7.Thm_GlobalTheory_NormOneUnit_inf_eq_one
import Theorems.hex_ce.hex_18.Thm_GlobalTheory_NormOneUnit_exists_star_ne
import Theorems.hex_5c.hex_db.Thm_GlobalTheory_NormOneUnit_conjP_notMem_QE
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d2.hex_e4.Thm_Formalism_L2_DIV_mem_kills
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1f.hex_f3.Thm_GlobalTheory_CharVal_valuation_conjP
import Theorems.hex_79.hex_33.Thm_GlobalTheory_Mem_Chr_Determ_inf_eq_one
import Theorems.hex_ae.hex_fe.Thm_GlobalTheory_Mem_ReadTwist_mem_qprime_iff
import Theorems.hex_fe.hex_8c.Thm_GlobalTheory_Mem_ReadTwist_tameAt
import Theorems.hex_94.hex_21.Thm_GlobalTheory_Mem_ReadTwist_trivOn
import Theorems.hex_9d.hex_03.Thm_GlobalTheory_Mem_UnrAe_finite_ramified
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
open Formalism.L2.Host (HChar atFin upF aboveF IsUnitAt ordF)
open GlobalTheory.CharVal (valuation_conjP conjP_conjP')
open GlobalTheory GlobalTheory.NormOneUnit
variable {X : Fields} {Pr : Primes X}
variable {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace GlobalTheory.NormOneUnit
theorem _root_.solution (hX : X.Ok) (hsel : IsSel X sel)
    (hu : ∀ v : HeightOneSpectrum (𝓞 X.F), v.asIdeal.ramificationIdxIn (𝓞 X.E) = 1) {σ₀ : X.K →+* ℂ} {ξ : HChar X.E}
    (h : GlobalTheory.Mem.Col2.Reads σ₀ (mu : Chr X.F X.E X.K) ξ) {x z : X.Eˣ} (hxz : (x : X.E) = z * star (x : X.E))
    (hz : ∀ P : HeightOneSpectrum (𝓞 X.E), P.valuation X.E (z : X.E) = 1) :
    ∏ P ∈ QE sel (mu : Chr X.F X.E X.K), ξ.locK P z = 1 := by
  have hmu := (mu : Tup X.F X.E X.K S).2
  obtain ⟨⟨⟨⟨⟨_, hopen⟩, _⟩, hid⟩, hwild⟩, _⟩ := hmu
  have hw : ∀ v, Formalism.L2.DIV.wildAt X.E v ≤ (mu : Chr X.F X.E X.K).ker := fun v =>
    Formalism.L2.DIV.mem_kills.mp (Subgroup.mem_iInf.mp hwild v)
  have hid' : (Formalism.L2.DIV.idF X.F X.E).range ≤ (mu : Chr X.F X.E X.K).ker := Formalism.L2.DIV.mem_kills.mp hid
  have ht : ∀ P, ξ.TameAt P := GlobalTheory.Mem.ReadTwist.tameAt h hw
  have hF : ξ.TrivOn X.F := GlobalTheory.Mem.ReadTwist.trivOn h hid'
  have hfin : (Qprime (mu : Chr X.F X.E X.K)).Finite := by
    refine ((GlobalTheory.Mem.UnrAe.finite_ramified ξ).image (fun P => P.under (𝓞 X.F))).subset ?_
    intro v hv
    obtain ⟨P, hP, hn⟩ := (GlobalTheory.Mem.ReadTwist.mem_qprime_iff h v).mp hv
    exact ⟨P, hn, hP⟩
  have hc := exists_star_ne hX
  have hun : ∀ P, P ∉ QE sel (mu : Chr X.F X.E X.K) → conjPrime₂ P ∉ QE sel (mu : Chr X.F X.E X.K) → ξ.UnrAt P := by
    intro P h1 h2
    by_contra hn
    have hq : P.under (𝓞 X.F) ∈ Qprime (mu : Chr X.F X.E X.K) :=
      (GlobalTheory.Mem.ReadTwist.mem_qprime_iff h _).mpr ⟨P, rfl, hn⟩
    have hs : sel (P.under (𝓞 X.F)) ∈ QE sel (mu : Chr X.F X.E X.K) := by
      classical
      unfold QE
      rw [dif_pos hfin]
      exact Finset.mem_image.mpr ⟨_, hfin.mem_toFinset.mpr hq, rfl⟩
    have hu' : (sel (P.under (𝓞 X.F))).under (𝓞 X.F) = P.under (𝓞 X.F) := by
      exact HeightOneSpectrum.ext (hsel _)
    rcases (under_eq_iff hX.star_F hX.rankE hc P (sel _)).mp hu' with h3 | h3
    · exact h1 (h3 ▸ hs)
    · exact h2 (h3 ▸ hs)
  have key := inf_mul_prod hX.star_F hX.rankE hc hu hF ht (fun P hP => conjP_notMem_QE mu hX hsel hP) hun hxz hz
  rwa [inf_eq_one h x, one_mul] at key
end GlobalTheory.NormOneUnit
