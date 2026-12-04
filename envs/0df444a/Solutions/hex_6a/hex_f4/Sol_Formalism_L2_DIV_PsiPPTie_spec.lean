-- Prove2me | solution 1 for Formalism.L2.DIV.PsiPPTie.spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:13:20.569066+00:00
-- url     : https://prove2.me/submissions/b0ffb3dd-b304-4a4c-9929-a1f8915d0eae

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Theorems.hex_e5.hex_2b.Thm_Formalism_L2_DIV_psiWeil_iff
import Theorems.hex_46.hex_22.Thm_Formalism_L2_DIV_LvlTie_pg_eq
import Theorems.hex_e3.hex_cf.Thm_Formalism_L2_DIV_LvlTie_eC_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
variable (D : Formalism.BasicNotions.D7) {G : Type} [Group G]
variable {D}
namespace Formalism.L2.DIV
namespace PsiPPTie
theorem _root_.solution {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G} {ψs : Ps →* D.what₂.LLˣ}
    {eG : G ≃* Formalism.BasicNotions.G0g D.nd} (h : PsiPPTie D P0 ψ0 Ps ψs eG) :
    ∃ (Pg : Finset (Pl D.host.E)) (pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg)
      (res : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1))
      (ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL) (eC : G ≃* G0 Pg D.R.r),
      LvlTie D P0 ψ0 Ps ψs eG Pg pl res ψ eC ∧ Pg = pgOf D ∧
      (∀ kv, ((pl kv : Pl D.host.E)) = D.naut.plGw kv.1 kv.2) ∧
      (∀ kv (c : kP (pl kv).1), D.what₂.embLL (ψ (pl kv).1 c) = psiTxt D (res kv) c) ∧
      ∀ g kv, eC g (pl kv) = Matrix.GeneralLinearGroup.map (res kv).symm.toRingHom (eG g kv) := by
  obtain ⟨Pg, pl, res, ψ, eC, h1, h2⟩ := h
  exact ⟨Pg, pl, res, ψ, eC, h1, h1.pg_eq, h1.place, (psiWeil_iff D Pg pl res ψ).mp h2,
    fun g kv => h1.eC_eq g kv⟩
end PsiPPTie
end Formalism.L2.DIV
