-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.CC.Surj.near_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:16:54.945683+00:00
-- url     : https://prove2.me/submissions/b9b302f2-9ed0-4cf6-b306-17801c9e7c54

import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_d9.hex_c8.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsAsmHformSmulRight
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_f8.hex_a3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountStmt
import Definitions.hex_a8.hex_14.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerDenominator
import Definitions.hex_7e.hex_3b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountSurj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.Surj
open Formalism.UG Formalism.UG.CS Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : Type} [Fintype n] [DecidableEq n]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace Formalism.MainNotions.Gaps.CC.Surj
theorem _root_.solution {a : 𝔸} {Λ : Submodule (𝓞 E) (n → E)} {y : n → E} (h : Near a Λ y) :
    inclAd (E := E) a • (fun i => ιA (y i)) ∈ latS (F := F) 𝔸 𝒮 Λ := by
  obtain ⟨d, c, hc, rfl, hy⟩ := h
  have hcS : inclAd (E := E) c ∈ 𝒮 := Subring.subset_closure (Or.inr ⟨⟨c, hc⟩, rfl⟩)
  have e : inclAd (E := E) (algebraMap F 𝔸 (d : F) * c) • (fun i => ιA (y i)) =
      (⟨inclAd (E := E) c, hcS⟩ : 𝒮) • (fun i => ιA (((algebraMap F E (d : F)) • y) i)) := by
    funext i
    show ((1 : E) ⊗ₜ[F] (algebraMap F 𝔸 (d : F) * c)) * ((y i) ⊗ₜ[F] (1 : 𝔸)) =
      ((1 : E) ⊗ₜ[F] c) * ((algebraMap F E (d : F) * y i) ⊗ₜ[F] (1 : 𝔸))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul,
      mul_one, mul_one, ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hy, rfl⟩)
end Formalism.MainNotions.Gaps.CC.Surj
