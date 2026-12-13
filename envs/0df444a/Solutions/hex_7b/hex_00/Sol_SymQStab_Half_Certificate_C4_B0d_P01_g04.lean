-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:05:54.021517+00:00
-- url     : https://prove2.me/submissions/0be83bfc-df62-419f-9758-54bee63de0d5

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B0d_sub_38_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11457080 11457080) (.lf 12321249 12936111)) (.spT (.lf 11433527 11433527) (.lf 12303209 12912058))) (.lf 17312722 17312722)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11410099 11410099) (.lf 12279191 12887284)) (.spT (.lf 11386795 11386795) (.lf 12255208 12857306))) (.lf 17270374 17270374)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22006669 22006669) (.lf 23727588 24971695)) (.spT (.lf 21967929 21967929) (.lf 23692864 24936972))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11363613 11363613) (.lf 12228081 12841381)) (.spT (.lf 11340554 11340554) (.lf 12216128 12817475))) (.lf 17228510 17228510)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11317615 11317615) (.lf 12192396 12798997)) (.spT (.lf 11294797 11294797) (.lf 12168559 12769201))) (.lf 17187120 17187120)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21929663 21929663) (.lf 23658141 24894554)) (.spT (.lf 21891863 21891863) (.lf 23635082 24859966))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11272097 11272097) (.lf 12150754 12746907)) (.spT (.lf 11249516 11249516) (.lf 12126976 12723128))) (.lf 17146197 17146197)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11227051 11227051) (.lf 12100470 12699858)) (.spT (.lf 11204703 11204703) (.lf 12082770 12676259))) (.lf 17105734 17105734)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21854521 21854521) (.lf 23582694 24822031)) (.spT (.lf 21817631 21817631) (.lf 23559664 24787486))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11182470 11182470) (.lf 12059197 12655275)) (.spT (.lf 11160352 11160352) (.lf 12041541 12631733))) (.lf 17065724 17065724)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11138347 11138347) (.lf 12018034 12608589)) (.spT (.lf 11116455 11116455) (.lf 11994561 12585116))) (.lf 17026159 17026159)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_38_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21781186 21781186) (.lf 23525197 24747680)) (.spT (.lf 21745177 21745177) (.lf 23490770 24713253))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_38 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11457080 11457080) (.lf 12321249 12936111)) (.spT (.lf 11433527 11433527) (.lf 12303209 12912058))) (.lf 17312722 17312722)) (.spT (.spC (.spT (.lf 11410099 11410099) (.lf 12279191 12887284)) (.spT (.lf 11386795 11386795) (.lf 12255208 12857306))) (.lf 17270374 17270374))) (.spC (.spT (.lf 22006669 22006669) (.lf 23727588 24971695)) (.spT (.lf 21967929 21967929) (.lf 23692864 24936972)))) (.spT (.spC (.spT (.spC (.spT (.lf 11363613 11363613) (.lf 12228081 12841381)) (.spT (.lf 11340554 11340554) (.lf 12216128 12817475))) (.lf 17228510 17228510)) (.spT (.spC (.spT (.lf 11317615 11317615) (.lf 12192396 12798997)) (.spT (.lf 11294797 11294797) (.lf 12168559 12769201))) (.lf 17187120 17187120))) (.spC (.spT (.lf 21929663 21929663) (.lf 23658141 24894554)) (.spT (.lf 21891863 21891863) (.lf 23635082 24859966))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11272097 11272097) (.lf 12150754 12746907)) (.spT (.lf 11249516 11249516) (.lf 12126976 12723128))) (.lf 17146197 17146197)) (.spT (.spC (.spT (.lf 11227051 11227051) (.lf 12100470 12699858)) (.spT (.lf 11204703 11204703) (.lf 12082770 12676259))) (.lf 17105734 17105734))) (.spC (.spT (.lf 21854521 21854521) (.lf 23582694 24822031)) (.spT (.lf 21817631 21817631) (.lf 23559664 24787486)))) (.spT (.spC (.spT (.spC (.spT (.lf 11182470 11182470) (.lf 12059197 12655275)) (.spT (.lf 11160352 11160352) (.lf 12041541 12631733))) (.lf 17065724 17065724)) (.spT (.spC (.spT (.lf 11138347 11138347) (.lf 12018034 12608589)) (.spT (.lf 11116455 11116455) (.lf 11994561 12585116))) (.lf 17026159 17026159))) (.spC (.spT (.lf 21781186 21781186) (.lf 23525197 24747680)) (.spT (.lf 21745177 21745177) (.lf 23490770 24713253)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩) (by decide +kernel) c4_B0d_sub_38_p0 c4_B0d_sub_38_p1) c4_B0d_sub_38_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩) (by decide +kernel) c4_B0d_sub_38_p3 c4_B0d_sub_38_p4) c4_B0d_sub_38_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩) (by decide +kernel) c4_B0d_sub_38_p6 c4_B0d_sub_38_p7) c4_B0d_sub_38_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩) (by decide +kernel) c4_B0d_sub_38_p9 c4_B0d_sub_38_p10) c4_B0d_sub_38_p11)))

private theorem c4_B0d_sub_39_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11094675 11094675) (.lf 11982862 12570399)) (.spT (.lf 11073005 11073005) (.lf 11959458 12546995))) (.lf 16987033 16987033)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11051446 11051446) (.lf 11938776 12526726)) (.spT (.lf 11029996 11029996) (.lf 11915549 12503499))) (.lf 16948339 16948339)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21709599 21709599) (.lf 23463140 24675841)) (.spT (.lf 21674444 21674444) (.lf 23428837 24641538))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11008654 11008654) (.lf 11898049 12480328)) (.spT (.lf 10987420 10987420) (.lf 11874878 12457158))) (.lf 16910070 16910070)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10966293 10966293) (.lf 11857515 12437824)) (.spT (.lf 10945272 10945272) (.lf 11834400 12414710))) (.lf 16872219 16872219)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21639706 21639706) (.lf 23399460 24606239)) (.spT (.lf 21605379 21605379) (.lf 23365183 24571962))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10924355 10924355) (.lf 11822846 12397474)) (.spT (.lf 10903544 10903544) (.lf 11794038 12374428))) (.lf 16834781 16834781)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10882835 10882835) (.lf 11776753 12351679)) (.spT (.lf 10862230 10862230) (.lf 11759510 12334436))) (.lf 16797748 16797748)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21571456 21571456) (.lf 23331045 24532588)) (.spT (.lf 21537931 21537931) (.lf 23308272 24509815))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10841727 10841727) (.lf 11736587 12308635)) (.spT (.lf 10821325 10821325) (.lf 11713664 12285712))) (.lf 16761116 16761116)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10801023 10801023) (.lf 11702169 12268858)) (.spT (.lf 10780821 10780821) (.lf 11679313 12251716))) (.lf 16724877 16724877)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_39_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21504798 21504798) (.lf 23274112 24474649)) (.spT (.lf 21472050 21472050) (.lf 23251428 24440622))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_39 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11094675 11094675) (.lf 11982862 12570399)) (.spT (.lf 11073005 11073005) (.lf 11959458 12546995))) (.lf 16987033 16987033)) (.spT (.spC (.spT (.lf 11051446 11051446) (.lf 11938776 12526726)) (.spT (.lf 11029996 11029996) (.lf 11915549 12503499))) (.lf 16948339 16948339))) (.spC (.spT (.lf 21709599 21709599) (.lf 23463140 24675841)) (.spT (.lf 21674444 21674444) (.lf 23428837 24641538)))) (.spT (.spC (.spT (.spC (.spT (.lf 11008654 11008654) (.lf 11898049 12480328)) (.spT (.lf 10987420 10987420) (.lf 11874878 12457158))) (.lf 16910070 16910070)) (.spT (.spC (.spT (.lf 10966293 10966293) (.lf 11857515 12437824)) (.spT (.lf 10945272 10945272) (.lf 11834400 12414710))) (.lf 16872219 16872219))) (.spC (.spT (.lf 21639706 21639706) (.lf 23399460 24606239)) (.spT (.lf 21605379 21605379) (.lf 23365183 24571962))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10924355 10924355) (.lf 11822846 12397474)) (.spT (.lf 10903544 10903544) (.lf 11794038 12374428))) (.lf 16834781 16834781)) (.spT (.spC (.spT (.lf 10882835 10882835) (.lf 11776753 12351679)) (.spT (.lf 10862230 10862230) (.lf 11759510 12334436))) (.lf 16797748 16797748))) (.spC (.spT (.lf 21571456 21571456) (.lf 23331045 24532588)) (.spT (.lf 21537931 21537931) (.lf 23308272 24509815)))) (.spT (.spC (.spT (.spC (.spT (.lf 10841727 10841727) (.lf 11736587 12308635)) (.spT (.lf 10821325 10821325) (.lf 11713664 12285712))) (.lf 16761116 16761116)) (.spT (.spC (.spT (.lf 10801023 10801023) (.lf 11702169 12268858)) (.spT (.lf 10780821 10780821) (.lf 11679313 12251716))) (.lf 16724877 16724877))) (.spC (.spT (.lf 21504798 21504798) (.lf 23274112 24474649)) (.spT (.lf 21472050 21472050) (.lf 23251428 24440622)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩) (by decide +kernel) c4_B0d_sub_39_p0 c4_B0d_sub_39_p1) c4_B0d_sub_39_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩) (by decide +kernel) c4_B0d_sub_39_p3 c4_B0d_sub_39_p4) c4_B0d_sub_39_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩) (by decide +kernel) c4_B0d_sub_39_p6 c4_B0d_sub_39_p7) c4_B0d_sub_39_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩) (by decide +kernel) c4_B0d_sub_39_p9 c4_B0d_sub_39_p10) c4_B0d_sub_39_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11457080 11457080) (.lf 12321249 12936111)) (.spT (.lf 11433527 11433527) (.lf 12303209 12912058))) (.lf 17312722 17312722)) (.spT (.spC (.spT (.lf 11410099 11410099) (.lf 12279191 12887284)) (.spT (.lf 11386795 11386795) (.lf 12255208 12857306))) (.lf 17270374 17270374))) (.spC (.spT (.lf 22006669 22006669) (.lf 23727588 24971695)) (.spT (.lf 21967929 21967929) (.lf 23692864 24936972)))) (.spT (.spC (.spT (.spC (.spT (.lf 11363613 11363613) (.lf 12228081 12841381)) (.spT (.lf 11340554 11340554) (.lf 12216128 12817475))) (.lf 17228510 17228510)) (.spT (.spC (.spT (.lf 11317615 11317615) (.lf 12192396 12798997)) (.spT (.lf 11294797 11294797) (.lf 12168559 12769201))) (.lf 17187120 17187120))) (.spC (.spT (.lf 21929663 21929663) (.lf 23658141 24894554)) (.spT (.lf 21891863 21891863) (.lf 23635082 24859966))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11272097 11272097) (.lf 12150754 12746907)) (.spT (.lf 11249516 11249516) (.lf 12126976 12723128))) (.lf 17146197 17146197)) (.spT (.spC (.spT (.lf 11227051 11227051) (.lf 12100470 12699858)) (.spT (.lf 11204703 11204703) (.lf 12082770 12676259))) (.lf 17105734 17105734))) (.spC (.spT (.lf 21854521 21854521) (.lf 23582694 24822031)) (.spT (.lf 21817631 21817631) (.lf 23559664 24787486)))) (.spT (.spC (.spT (.spC (.spT (.lf 11182470 11182470) (.lf 12059197 12655275)) (.spT (.lf 11160352 11160352) (.lf 12041541 12631733))) (.lf 17065724 17065724)) (.spT (.spC (.spT (.lf 11138347 11138347) (.lf 12018034 12608589)) (.spT (.lf 11116455 11116455) (.lf 11994561 12585116))) (.lf 17026159 17026159))) (.spC (.spT (.lf 21781186 21781186) (.lf 23525197 24747680)) (.spT (.lf 21745177 21745177) (.lf 23490770 24713253)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11094675 11094675) (.lf 11982862 12570399)) (.spT (.lf 11073005 11073005) (.lf 11959458 12546995))) (.lf 16987033 16987033)) (.spT (.spC (.spT (.lf 11051446 11051446) (.lf 11938776 12526726)) (.spT (.lf 11029996 11029996) (.lf 11915549 12503499))) (.lf 16948339 16948339))) (.spC (.spT (.lf 21709599 21709599) (.lf 23463140 24675841)) (.spT (.lf 21674444 21674444) (.lf 23428837 24641538)))) (.spT (.spC (.spT (.spC (.spT (.lf 11008654 11008654) (.lf 11898049 12480328)) (.spT (.lf 10987420 10987420) (.lf 11874878 12457158))) (.lf 16910070 16910070)) (.spT (.spC (.spT (.lf 10966293 10966293) (.lf 11857515 12437824)) (.spT (.lf 10945272 10945272) (.lf 11834400 12414710))) (.lf 16872219 16872219))) (.spC (.spT (.lf 21639706 21639706) (.lf 23399460 24606239)) (.spT (.lf 21605379 21605379) (.lf 23365183 24571962))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10924355 10924355) (.lf 11822846 12397474)) (.spT (.lf 10903544 10903544) (.lf 11794038 12374428))) (.lf 16834781 16834781)) (.spT (.spC (.spT (.lf 10882835 10882835) (.lf 11776753 12351679)) (.spT (.lf 10862230 10862230) (.lf 11759510 12334436))) (.lf 16797748 16797748))) (.spC (.spT (.lf 21571456 21571456) (.lf 23331045 24532588)) (.spT (.lf 21537931 21537931) (.lf 23308272 24509815)))) (.spT (.spC (.spT (.spC (.spT (.lf 10841727 10841727) (.lf 11736587 12308635)) (.spT (.lf 10821325 10821325) (.lf 11713664 12285712))) (.lf 16761116 16761116)) (.spT (.spC (.spT (.lf 10801023 10801023) (.lf 11702169 12268858)) (.spT (.lf 10780821 10780821) (.lf 11679313 12251716))) (.lf 16724877 16724877))) (.spC (.spT (.lf 21504798 21504798) (.lf 23274112 24474649)) (.spT (.lf 21472050 21472050) (.lf 23251428 24440622)))))) = true) :=
  ⟨c4_B0d_sub_38, c4_B0d_sub_39⟩
