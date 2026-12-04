-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.conv_locIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:29.316411+00:00
-- url     : https://prove2.me/submissions/8a8b7838-026a-4402-96b2-cda8e8b2468d

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Definitions.hex_b5.hex_32.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountWaLat
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Theorems.hex_2f.hex_90.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_eps_mem
import Theorems.hex_38.hex_9e.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_eps_mem_conv
import Theorems.hex_26.hex_8f.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_IE_latS_iff
import Theorems.hex_c8.hex_3d.Thm_Formalism_MainNotions_Gaps_CC_Surj_conv_bc_mulVec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d9.hex_dc.Thm_Formalism_MainNotions_Gaps_CC_Surj_mem_loc_iff
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp
import Theorems.hex_4d.hex_ea.Thm_Formalism_UG_P_csGlob_intAdApprox
import Theorems.hex_1c.hex_c8.Thm_Formalism_UG_P_global_lattice_isLattice_holds
import Theorems.hex_cc.hex_32.Thm_Formalism_UG_P_span_recovery_of_integral_adelic_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
local notation "Sv[" v "]" => tensInt (F := F) (adicCompletion F v) (intOE E)
  (ValuationSubring.toSubring (adicCompletionIntegers F v))
local notation "ιv[" v "]" => inclE (F := F) (E := E) (adicCompletion F v)
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution [StarRing E] (σ : E →ₐ[F] E) (hσ : (σ : E →+* E) = starRingEnd E)
    (hfix : ∀ e, σ e = e → ∃ a : F, algebraMap F E a = e)
    (Λ : Submodule (𝓞 E) (n → E)) (hfin : Module.Finite (𝓞 E) Λ)
    (hspan : Submodule.span E (Λ : Set (n → E)) = ⊤) (g : GL n 𝒜)
    (p : Ideal (𝓞 E)) [p.IsPrime] (v : HeightOneSpectrum (𝓞 F))
    (hv : v.asIdeal = p.comap (algebraMap (𝓞 F) (𝓞 E))) (x : n → E) :
    x ∈ Formalism.HermitianLatticesTheory.loc (K := E) p (globLat g Λ) ↔
      (((bc (prV (E := E) v) g)⁻¹ : GL n (E ⊗[F] v.adicCompletion F)) :
        Matrix n n (E ⊗[F] v.adicCompletion F)) *ᵥ (fun i => ιv[v] (x i)) ∈
        latS (F := F) (v.adicCompletion F) Sv[v] Λ := by
  have hlat := global_lattice_isLattice_holds F E n Λ hfin hspan g
  have hfinM : Module.Finite (𝓞 E) (globLat g Λ) := Module.Finite.iff_fg.2 hlat.fg
  have hspanM := hlat.span_eq_top
  rw [mem_loc_iff σ hσ hfix p v.asIdeal hv]
  have step1 : (∃ d : 𝓞 F, d ∉ v.asIdeal ∧ (algebraMap F E (d : F)) • x ∈ globLat g Λ) ↔
      (fun i => afsplitEps E v * ιA (x i)) ∈ latS (F := F) 𝔸 𝒮 (globLat g Λ) :=
    ⟨fun ⟨d, hd, hx⟩ => conv_eps_mem v _ x d hd hx, conv_eps_mem_conv v _ hfinM hspanM x⟩
  rw [step1, ← conv_IE_latS_iff]
  refine Iff.trans (span_recovery_of_integral_adelic_approx csGlob_intAdApprox F E n Λ hfin hspan g
    (fun i => afsplitEps E v * ιA (x i))) ?_
  have h1 : (((bc (prV (E := E) v) g)⁻¹ : GL n (E ⊗[F] v.adicCompletion F)) :
        Matrix n n (E ⊗[F] v.adicCompletion F)) *ᵥ (fun i => ιv[v] (x i)) =
      fun i => prV (E := E) v ((((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *ᵥ fun i => ιA (x i)) i) := by
    rw [← map_inv, ← conv_bc_mulVec]
    rfl
  have h2 : ((g⁻¹ : GL n 𝒜) : Matrix n n 𝒜) *ᵥ (fun i => afsplitEps E v * ιA (x i)) =
      fun i => afsplitIE v (((((bc (prV (E := E) v) g)⁻¹ : GL n (E ⊗[F] v.adicCompletion F)) :
        Matrix n n (E ⊗[F] v.adicCompletion F)) *ᵥ (fun i => ιv[v] (x i))) i) := by
    rw [h1]
    funext i
    rw [afsplit_decomp]
    have : (fun i => afsplitEps E v * ιA (x i)) = afsplitEps E v • (fun i => ιA (x i)) := rfl
    rw [this, mulVec_smul]
    rfl
  rw [h2]
end Formalism.MainNotions.Gaps.CC.Surj
