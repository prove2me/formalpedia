-- Prove2me | solution 1 for Formalism.L2.DIV.LvlTie.pl_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:49:51.595928+00:00
-- url     : https://prove2.me/submissions/f1339cf4-8517-4cd9-a118-2cf337b141c1

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm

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
variable {D : Formalism.BasicNotions.D7} {G : Type} [Group G] {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {Ps : Subgroup G}
  {ψs : Ps →* D.what₂.LLˣ} {eG : G ≃* Formalism.BasicNotions.G0g D.nd} {Pg : Finset (Pl D.host.E)}
  {pl : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg} {res : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl kv).1 ≃+* ZMod (D.host.g kv.1)}
  {ψ : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL} {eC : G ≃* G0 Pg D.R.r}
namespace Formalism.L2.DIV
namespace LvlTie
theorem _root_.solution {pl' : (Σ k : Fin 2, D.nd.PlG k) ≃ ↥Pg}
    {res' : ∀ kv : (Σ k : Fin 2, D.nd.PlG k), kP (pl' kv).1 ≃+* ZMod (D.host.g kv.1)}
    {ψ' : ∀ PP : Pl D.host.E, AddChar (kP PP) D.what₂.LL} {eC' : G ≃* G0 Pg D.R.r}
    (h : LvlTie D P0 ψ0 Ps ψs eG Pg pl res ψ eC) (h' : LvlTie D P0 ψ0 Ps ψs eG Pg pl' res' ψ' eC') : pl = pl' :=
  Equiv.ext fun kv => Subtype.ext (by rw [h.place, h'.place])
end LvlTie
end Formalism.L2.DIV
