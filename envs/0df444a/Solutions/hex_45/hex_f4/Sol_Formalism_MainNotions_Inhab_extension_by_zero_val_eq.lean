-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.extension_by_zero_val_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:34:09.700981+00:00
-- url     : https://prove2.me/submissions/41996c65-5914-4e45-92c5-69c0570e4c90

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {D D' : D7} {P : Prop} (_he : P)
    (hTT : D.host.TT.image Formalism.HC.Frame.A.val = D'.host.TT.image Formalism.HC.Frame.A.val) (f : D.host.TT → ℤ) (f' : D'.host.TT → ℤ)
    (hf : ∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val → f t = f' t')
    (t : G.HH D) (t' : G.HH D') (ht : t.val = t'.val) :
    (if h : t ∈ D.host.TT then f ⟨t, h⟩ else 0) = (if h : t' ∈ D'.host.TT then f' ⟨t', h⟩ else 0) := by

  have key : ∀ {E E' : D7} (s : G.HH E) (s' : G.HH E'),
      E.host.TT.image Formalism.HC.Frame.A.val = E'.host.TT.image Formalism.HC.Frame.A.val →
      s.val = s'.val → s ∈ E.host.TT → s' ∈ E'.host.TT := by
    intro E E' s s' hT hs hm
    have h1 : s.val ∈ E'.host.TT.image Formalism.HC.Frame.A.val := by
      rw [← hT]
      exact Finset.mem_image_of_mem _ hm
    obtain ⟨u, hu, hu'⟩ := Finset.mem_image.mp h1
    have hus : u = s' := Fin.ext (hu'.trans hs)
    exact hus ▸ hu
  by_cases h : t ∈ D.host.TT
  · have h' := key t t' hTT ht h
    rw [dif_pos h, dif_pos h']
    exact hf ⟨t, h⟩ ⟨t', h'⟩ ht
  · have h' : t' ∉ D'.host.TT := fun h' => h (key t' t hTT.symm ht.symm h')
    rw [dif_neg h, dif_neg h']
end Formalism.MainNotions.Inhab
