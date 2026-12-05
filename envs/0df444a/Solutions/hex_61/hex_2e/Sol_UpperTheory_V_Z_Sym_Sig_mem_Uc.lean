-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Sig.mem_Uc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:47:52.641908+00:00
-- url     : https://prove2.me/submissions/203b2ee2-5a34-4951-bb31-c4217e5d84cf

import Definitions.hex_8f.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_UnitaryDoubleCosetIndicator
import Definitions.hex_19.hex_5e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_SignatureIntegrality_LevelTorusLeTorus
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_a3.hex_4c.Thm_UpperTheory_V_Hi_GlAx_mem_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Sig
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace UpperTheory.V.Z.Sym.Sig
theorem _root_.solution {c : ℕ} {u : kˣ} : u ∈ Uc k c ↔ valuation k (u : k) = 1 ∧ valuation k ((u : k) - 1) ≤ uniformizer k ^ (c : ℤ) := by
  constructor
  · intro h
    refine ⟨Uc_le_Uo k c h, ?_⟩
    obtain ⟨v, hv, rfl⟩ := h
    have h1 : Ideal.Quotient.mk _ (v : 𝒪[k]) = 1 := congrArg Units.val hv
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq, GlAx.mem_pow] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    obtain ⟨v, hv⟩ := (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.integer.integers (valuation k))
      (x := (⟨u, h1.le⟩ : 𝒪[k]))).2 h1
    refine ⟨v, Units.ext ?_, Units.ext (congrArg Subtype.val hv)⟩
    change Ideal.Quotient.mk _ (v : 𝒪[k]) = Ideal.Quotient.mk _ 1
    rw [Ideal.Quotient.eq, GlAx.mem_pow, hv]
    exact h2
end UpperTheory.V.Z.Sym.Sig
