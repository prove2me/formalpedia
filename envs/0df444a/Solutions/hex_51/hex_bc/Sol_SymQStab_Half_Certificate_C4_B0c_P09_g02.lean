-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P09_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:06.104268+00:00
-- url     : https://prove2.me/submissions/247c4ad1-d33c-4dd3-ac5a-635c72c1207b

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_145_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13867644 13867644) (.lf 15040388 15304199)) (.spT (.lf 13853042 13853042) (.lf 15011098 15289554))) (.lf 20406332 20406332)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13838512 13838512) (.lf 14996432 15280968)) (.spT (.lf 13824053 13824053) (.lf 14989116 15266337))) (.lf 20383584 20383584)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25643129 25643129) (.lf 30879927 30879927)) (.spT (.lf 25625432 25625432) (.lf 30867279 30867279))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13809666 13809666) (.lf 14981765 15258017)) (.spT (.lf 13795349 13795349) (.lf 14967163 15236114))) (.lf 20361159 20361159)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13781102 13781102) (.lf 14952518 15220232)) (.spT (.lf 13766925 13766925) (.lf 14937930 15205645))) (.lf 20339055 20339055)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25608088 25608088) (.lf 30855017 30855017)) (.spT (.lf 25591095 25591095) (.lf 30843135 30843135))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13752818 13752818) (.lf 14916074 15190102)) (.spT (.lf 13738779 13738779) (.lf 14908790 15182819))) (.lf 20317267 20317267)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13724809 13724809) (.lf 14894188 15166968)) (.spT (.lf 13710908 13710908) (.lf 14886912 15152415))) (.lf 20295792 20295792)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25574449 25574449) (.lf 30831631 30831631)) (.spT (.lf 25558146 25558146) (.lf 30820500 30820500))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13697074 13697074) (.lf 14872381 15138110)) (.spT (.lf 13683308 13683308) (.lf 14857850 15123579))) (.lf 20274627 20274627)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13669609 13669609) (.lf 14843220 15110368)) (.spT (.lf 13655976 13655976) (.lf 14835968 15095866))) (.lf 20253769 20253769)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_145_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25542183 25542183) (.lf 30809739 30809739)) (.spT (.lf 25526556 25526556) (.lf 30799344 30799344))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_145 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13867644 13867644) (.lf 15040388 15304199)) (.spT (.lf 13853042 13853042) (.lf 15011098 15289554))) (.lf 20406332 20406332)) (.spT (.spC (.spT (.lf 13838512 13838512) (.lf 14996432 15280968)) (.spT (.lf 13824053 13824053) (.lf 14989116 15266337))) (.lf 20383584 20383584))) (.spC (.spT (.lf 25643129 25643129) (.lf 30879927 30879927)) (.spT (.lf 25625432 25625432) (.lf 30867279 30867279)))) (.spT (.spC (.spT (.spC (.spT (.lf 13809666 13809666) (.lf 14981765 15258017)) (.spT (.lf 13795349 13795349) (.lf 14967163 15236114))) (.lf 20361159 20361159)) (.spT (.spC (.spT (.lf 13781102 13781102) (.lf 14952518 15220232)) (.spT (.lf 13766925 13766925) (.lf 14937930 15205645))) (.lf 20339055 20339055))) (.spC (.spT (.lf 25608088 25608088) (.lf 30855017 30855017)) (.spT (.lf 25591095 25591095) (.lf 30843135 30843135))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13752818 13752818) (.lf 14916074 15190102)) (.spT (.lf 13738779 13738779) (.lf 14908790 15182819))) (.lf 20317267 20317267)) (.spT (.spC (.spT (.lf 13724809 13724809) (.lf 14894188 15166968)) (.spT (.lf 13710908 13710908) (.lf 14886912 15152415))) (.lf 20295792 20295792))) (.spC (.spT (.lf 25574449 25574449) (.lf 30831631 30831631)) (.spT (.lf 25558146 25558146) (.lf 30820500 30820500)))) (.spT (.spC (.spT (.spC (.spT (.lf 13697074 13697074) (.lf 14872381 15138110)) (.spT (.lf 13683308 13683308) (.lf 14857850 15123579))) (.lf 20274627 20274627)) (.spT (.spC (.spT (.lf 13669609 13669609) (.lf 14843220 15110368)) (.spT (.lf 13655976 13655976) (.lf 14835968 15095866))) (.lf 20253769 20253769))) (.spC (.spT (.lf 25542183 25542183) (.lf 30809739 30809739)) (.spT (.lf 25526556 25526556) (.lf 30799344 30799344)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225693917924448794717253009408, 0, true⟩) (by decide +kernel) c4_B0c_sub_145_p0 c4_B0c_sub_145_p1) c4_B0c_sub_145_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225848660429359467251615399936, 0, true⟩) (by decide +kernel) c4_B0c_sub_145_p3 c4_B0c_sub_145_p4) c4_B0c_sub_145_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩) (by decide +kernel) c4_B0c_sub_145_p6 c4_B0c_sub_145_p7) c4_B0c_sub_145_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩) (by decide +kernel) c4_B0c_sub_145_p9 c4_B0c_sub_145_p10) c4_B0c_sub_145_p11)))

private theorem c4_B0c_sub_146_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13642410 13642410) (.lf 14821564 15086341)) (.spT (.lf 13628910 13628910) (.lf 14807075 15071853))) (.lf 20233213 20233213)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13615475 13615475) (.lf 14799781 15057367)) (.spT (.lf 13602106 13602106) (.lf 14792544 15050130))) (.lf 20212958 20212958)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25511262 25511262) (.lf 30789311 30789311)) (.spT (.lf 25496298 25496298) (.lf 30779638 30779638))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13588801 13588801) (.lf 14775693 15032652)) (.spT (.lf 13575561 13575561) (.lf 14761235 15025423))) (.lf 20192999 20192999)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13562385 13562385) (.lf 14741804 15005963)) (.spT (.lf 13549273 13549273) (.lf 14734599 14991553))) (.lf 20173334 20173334)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25481659 25481659) (.lf 30770320 30770320)) (.spT (.lf 25467344 25467344) (.lf 30761354 30761354))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13536225 13536225) (.lf 14717153 14981617)) (.spT (.lf 13523239 13523239) (.lf 14709960 14967231))) (.lf 20153960 20153960)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13510316 13510316) (.lf 14697701 14952953)) (.spT (.lf 13497456 13497456) (.lf 14690532 14945783))) (.lf 20134873 20134873)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25453348 25453348) (.lf 30752737 30752737)) (.spT (.lf 25439669 25439669) (.lf 30744465 30744465))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13484657 13484657) (.lf 14676182 14931658)) (.spT (.lf 13471921 13471921) (.lf 14661864 14917340))) (.lf 19932027 20269387)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13459245 13459245) (.lf 14654726 14907678)) (.spT (.lf 13446631 13446631) (.lf 14640421 14893373))) (.lf 19912600 20249927)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_146_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25426304 25426304) (.lf 30736536 30736536)) (.spT (.lf 25413249 25413249) (.lf 30728946 30728946))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_146 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13642410 13642410) (.lf 14821564 15086341)) (.spT (.lf 13628910 13628910) (.lf 14807075 15071853))) (.lf 20233213 20233213)) (.spT (.spC (.spT (.lf 13615475 13615475) (.lf 14799781 15057367)) (.spT (.lf 13602106 13602106) (.lf 14792544 15050130))) (.lf 20212958 20212958))) (.spC (.spT (.lf 25511262 25511262) (.lf 30789311 30789311)) (.spT (.lf 25496298 25496298) (.lf 30779638 30779638)))) (.spT (.spC (.spT (.spC (.spT (.lf 13588801 13588801) (.lf 14775693 15032652)) (.spT (.lf 13575561 13575561) (.lf 14761235 15025423))) (.lf 20192999 20192999)) (.spT (.spC (.spT (.lf 13562385 13562385) (.lf 14741804 15005963)) (.spT (.lf 13549273 13549273) (.lf 14734599 14991553))) (.lf 20173334 20173334))) (.spC (.spT (.lf 25481659 25481659) (.lf 30770320 30770320)) (.spT (.lf 25467344 25467344) (.lf 30761354 30761354))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13536225 13536225) (.lf 14717153 14981617)) (.spT (.lf 13523239 13523239) (.lf 14709960 14967231))) (.lf 20153960 20153960)) (.spT (.spC (.spT (.lf 13510316 13510316) (.lf 14697701 14952953)) (.spT (.lf 13497456 13497456) (.lf 14690532 14945783))) (.lf 20134873 20134873))) (.spC (.spT (.lf 25453348 25453348) (.lf 30752737 30752737)) (.spT (.lf 25439669 25439669) (.lf 30744465 30744465)))) (.spT (.spC (.spT (.spC (.spT (.lf 13484657 13484657) (.lf 14676182 14931658)) (.spT (.lf 13471921 13471921) (.lf 14661864 14917340))) (.lf 19932027 20269387)) (.spT (.spC (.spT (.lf 13459245 13459245) (.lf 14654726 14907678)) (.spT (.lf 13446631 13446631) (.lf 14640421 14893373))) (.lf 19912600 20249927))) (.spC (.spT (.lf 25426304 25426304) (.lf 30736536 30736536)) (.spT (.lf 25413249 25413249) (.lf 30728946 30728946)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩) (by decide +kernel) c4_B0c_sub_146_p0 c4_B0c_sub_146_p1) c4_B0c_sub_146_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩) (by decide +kernel) c4_B0c_sub_146_p3 c4_B0c_sub_146_p4) c4_B0c_sub_146_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩) (by decide +kernel) c4_B0c_sub_146_p6 c4_B0c_sub_146_p7) c4_B0c_sub_146_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩) (by decide +kernel) c4_B0c_sub_146_p9 c4_B0c_sub_146_p10) c4_B0c_sub_146_p11)))

private theorem c4_B0c_sub_147_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13434077 13434077) (.lf 14633307 14885187)) (.spT (.lf 13421584 13421584) (.lf 14619017 14863752))) (.lf 19893206 20236524)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13409151 13409151) (.lf 14609322 14859980)) (.spT (.lf 13396778 13396778) (.lf 14595069 14845727))) (.spC (.lf 19880942 20232603) (.lf 19880942 20232603))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25400501 25400501) (.lf 30721691 30721691)) (.spT (.lf 25388058 25388058) (.lf 30714770 30714770))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13384464 13384464) (.lf 14592451 14837438)) (.spT (.lf 13372209 13372209) (.lf 14578228 14823215))) (.spC (.lf 19861537 20204834) (.lf 19861537 20204834))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13360013 13360013) (.lf 14563992 14809025)) (.spT (.lf 13347875 13347875) (.lf 14549783 14794817))) (.spC (.lf 19858942 20185389) (.lf 19858942 20185389))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25375917 25375917) (.lf 30708178 30708178)) (.spT (.lf 25364074 25364074) (.lf 30701913 30701913))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13335796 13335796) (.lf 14542679 14783992)) (.spT (.lf 13323774 13323774) (.lf 14528484 14776894))) (.spC (.lf 19839558 20188677) (.lf 19820183 20159615))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13311810 13311810) (.lf 14521372 14760138)) (.spT (.lf 13299903 13299903) (.lf 14507191 14753047))) (.spC (.lf 19820164 20169218) (.lf 19810486 20149862))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25352528 25352528) (.lf 30695973 30695973)) (.spT (.lf 25341275 25341275) (.lf 30690353 30690353))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13288054 13288054) (.lf 14496709 14735787)) (.spT (.lf 13276260 13276260) (.lf 14489631 14728708))) (.spC (.lf 19800626 20135679) (.lf 19790948 20126002))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13264524 13264524) (.lf 14477367 14713319)) (.spT (.lf 13252843 13252843) (.lf 14463257 14706263))) (.spC (.lf 19767235 20124693) (.lf 19767235 20124693))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_147_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25330313 25330313) (.lf 30685052 30685052)) (.spT (.lf 25319638 25319638) (.lf 30680066 30680066))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_147 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13434077 13434077) (.lf 14633307 14885187)) (.spT (.lf 13421584 13421584) (.lf 14619017 14863752))) (.lf 19893206 20236524)) (.spT (.spC (.spT (.lf 13409151 13409151) (.lf 14609322 14859980)) (.spT (.lf 13396778 13396778) (.lf 14595069 14845727))) (.spC (.lf 19880942 20232603) (.lf 19880942 20232603)))) (.spC (.spT (.lf 25400501 25400501) (.lf 30721691 30721691)) (.spT (.lf 25388058 25388058) (.lf 30714770 30714770)))) (.spT (.spC (.spT (.spC (.spT (.lf 13384464 13384464) (.lf 14592451 14837438)) (.spT (.lf 13372209 13372209) (.lf 14578228 14823215))) (.spC (.lf 19861537 20204834) (.lf 19861537 20204834))) (.spT (.spC (.spT (.lf 13360013 13360013) (.lf 14563992 14809025)) (.spT (.lf 13347875 13347875) (.lf 14549783 14794817))) (.spC (.lf 19858942 20185389) (.lf 19858942 20185389)))) (.spC (.spT (.lf 25375917 25375917) (.lf 30708178 30708178)) (.spT (.lf 25364074 25364074) (.lf 30701913 30701913))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13335796 13335796) (.lf 14542679 14783992)) (.spT (.lf 13323774 13323774) (.lf 14528484 14776894))) (.spC (.lf 19839558 20188677) (.lf 19820183 20159615))) (.spT (.spC (.spT (.lf 13311810 13311810) (.lf 14521372 14760138)) (.spT (.lf 13299903 13299903) (.lf 14507191 14753047))) (.spC (.lf 19820164 20169218) (.lf 19810486 20149862)))) (.spC (.spT (.lf 25352528 25352528) (.lf 30695973 30695973)) (.spT (.lf 25341275 25341275) (.lf 30690353 30690353)))) (.spT (.spC (.spT (.spC (.spT (.lf 13288054 13288054) (.lf 14496709 14735787)) (.spT (.lf 13276260 13276260) (.lf 14489631 14728708))) (.spC (.lf 19800626 20135679) (.lf 19790948 20126002))) (.spT (.spC (.spT (.lf 13264524 13264524) (.lf 14477367 14713319)) (.spT (.lf 13252843 13252843) (.lf 14463257 14706263))) (.spC (.lf 19767235 20124693) (.lf 19767235 20124693)))) (.spC (.spT (.lf 25330313 25330313) (.lf 30685052 30685052)) (.spT (.lf 25319638 25319638) (.lf 30680066 30680066)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩) (by decide +kernel) c4_B0c_sub_147_p0 c4_B0c_sub_147_p1) c4_B0c_sub_147_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩) (by decide +kernel) c4_B0c_sub_147_p3 c4_B0c_sub_147_p4) c4_B0c_sub_147_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩) (by decide +kernel) c4_B0c_sub_147_p6 c4_B0c_sub_147_p7) c4_B0c_sub_147_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩) (by decide +kernel) c4_B0c_sub_147_p9 c4_B0c_sub_147_p10) c4_B0c_sub_147_p11)))

private theorem c4_B0c_sub_148_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39351500 39351500) (.lf 49477328 49477328)) (.spT (.lf 39324603 39324603) (.lf 49457622 49457622))) (.spT (.spC (.lf 38834232 39735925) (.lf 38834232 39735925)) (.lf 49429511 49429511))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_148_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38796335 39698196) (.lf 38796335 39698196)) (.lf 49394677 49394677)) (.spT (.spC (.lf 38777401 39657992) (.lf 38777401 39657992)) (.lf 49362800 49362800))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_148_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38739551 39620298) (.lf 38739551 39620298)) (.lf 49333804 49333804)) (.spT (.spC (.lf 38720644 39580153) (.lf 38720644 39580153)) (.lf 49307618 49307618))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_148_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38682831 39542486) (.lf 38682831 39542486)) (.lf 49284174 49284174)) (.spT (.spC (.lf 38663943 39502380) (.lf 38663943 39502380)) (.lf 49263405 49263405))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_148_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38560127 39398687) (.lf 38560127 39398687)) (.lf 49245248 49245248)) (.spT (.spC (.lf 38541298 39379942) (.lf 38541298 39379942)) (.lf 49229642 49229642))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_148_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38437450 39339935) (.lf 38437450 39339935)) (.lf 49216530 49216530)) (.spT (.spC (.lf 38437450 39318675) (.lf 38437450 39318675)) (.lf 49205854 49205854))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_148_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38418673 39299939) (.lf 38418673 39299939)) (.lf 49197561 49197561)) (.spT (.spC (.lf 38418673 39257441) (.lf 38418673 39257441)) (.lf 49191600 49191600))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_148_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38399923 39196275) (.lf 38399923 39196275)) (.lf 49187919 49187919)) (.spT (.spC (.lf 38357445 39175036) (.lf 38357445 39175036)) (.lf 49186471 49186471))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_148 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39351500 39351500) (.lf 49477328 49477328)) (.spT (.lf 39324603 39324603) (.lf 49457622 49457622))) (.spT (.spC (.lf 38834232 39735925) (.lf 38834232 39735925)) (.lf 49429511 49429511))) (.spC (.spT (.spC (.lf 38796335 39698196) (.lf 38796335 39698196)) (.lf 49394677 49394677)) (.spT (.spC (.lf 38777401 39657992) (.lf 38777401 39657992)) (.lf 49362800 49362800)))) (.spC (.spC (.spT (.spC (.lf 38739551 39620298) (.lf 38739551 39620298)) (.lf 49333804 49333804)) (.spT (.spC (.lf 38720644 39580153) (.lf 38720644 39580153)) (.lf 49307618 49307618))) (.spC (.spT (.spC (.lf 38682831 39542486) (.lf 38682831 39542486)) (.lf 49284174 49284174)) (.spT (.spC (.lf 38663943 39502380) (.lf 38663943 39502380)) (.lf 49263405 49263405))))) (.spC (.spC (.spC (.spT (.spC (.lf 38560127 39398687) (.lf 38560127 39398687)) (.lf 49245248 49245248)) (.spT (.spC (.lf 38541298 39379942) (.lf 38541298 39379942)) (.lf 49229642 49229642))) (.spC (.spT (.spC (.lf 38437450 39339935) (.lf 38437450 39339935)) (.lf 49216530 49216530)) (.spT (.spC (.lf 38437450 39318675) (.lf 38437450 39318675)) (.lf 49205854 49205854)))) (.spC (.spC (.spT (.spC (.lf 38418673 39299939) (.lf 38418673 39299939)) (.lf 49197561 49197561)) (.spT (.spC (.lf 38418673 39257441) (.lf 38418673 39257441)) (.lf 49191600 49191600))) (.spC (.spT (.spC (.lf 38399923 39196275) (.lf 38399923 39196275)) (.lf 49187919 49187919)) (.spT (.spC (.lf 38357445 39175036) (.lf 38357445 39175036)) (.lf 49186471 49186471)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B0c_sub_148_p0 c4_B0c_sub_148_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) c4_B0c_sub_148_p2 c4_B0c_sub_148_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) c4_B0c_sub_148_p4 c4_B0c_sub_148_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) c4_B0c_sub_148_p6 c4_B0c_sub_148_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13867644 13867644) (.lf 15040388 15304199)) (.spT (.lf 13853042 13853042) (.lf 15011098 15289554))) (.lf 20406332 20406332)) (.spT (.spC (.spT (.lf 13838512 13838512) (.lf 14996432 15280968)) (.spT (.lf 13824053 13824053) (.lf 14989116 15266337))) (.lf 20383584 20383584))) (.spC (.spT (.lf 25643129 25643129) (.lf 30879927 30879927)) (.spT (.lf 25625432 25625432) (.lf 30867279 30867279)))) (.spT (.spC (.spT (.spC (.spT (.lf 13809666 13809666) (.lf 14981765 15258017)) (.spT (.lf 13795349 13795349) (.lf 14967163 15236114))) (.lf 20361159 20361159)) (.spT (.spC (.spT (.lf 13781102 13781102) (.lf 14952518 15220232)) (.spT (.lf 13766925 13766925) (.lf 14937930 15205645))) (.lf 20339055 20339055))) (.spC (.spT (.lf 25608088 25608088) (.lf 30855017 30855017)) (.spT (.lf 25591095 25591095) (.lf 30843135 30843135))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13752818 13752818) (.lf 14916074 15190102)) (.spT (.lf 13738779 13738779) (.lf 14908790 15182819))) (.lf 20317267 20317267)) (.spT (.spC (.spT (.lf 13724809 13724809) (.lf 14894188 15166968)) (.spT (.lf 13710908 13710908) (.lf 14886912 15152415))) (.lf 20295792 20295792))) (.spC (.spT (.lf 25574449 25574449) (.lf 30831631 30831631)) (.spT (.lf 25558146 25558146) (.lf 30820500 30820500)))) (.spT (.spC (.spT (.spC (.spT (.lf 13697074 13697074) (.lf 14872381 15138110)) (.spT (.lf 13683308 13683308) (.lf 14857850 15123579))) (.lf 20274627 20274627)) (.spT (.spC (.spT (.lf 13669609 13669609) (.lf 14843220 15110368)) (.spT (.lf 13655976 13655976) (.lf 14835968 15095866))) (.lf 20253769 20253769))) (.spC (.spT (.lf 25542183 25542183) (.lf 30809739 30809739)) (.spT (.lf 25526556 25526556) (.lf 30799344 30799344)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13642410 13642410) (.lf 14821564 15086341)) (.spT (.lf 13628910 13628910) (.lf 14807075 15071853))) (.lf 20233213 20233213)) (.spT (.spC (.spT (.lf 13615475 13615475) (.lf 14799781 15057367)) (.spT (.lf 13602106 13602106) (.lf 14792544 15050130))) (.lf 20212958 20212958))) (.spC (.spT (.lf 25511262 25511262) (.lf 30789311 30789311)) (.spT (.lf 25496298 25496298) (.lf 30779638 30779638)))) (.spT (.spC (.spT (.spC (.spT (.lf 13588801 13588801) (.lf 14775693 15032652)) (.spT (.lf 13575561 13575561) (.lf 14761235 15025423))) (.lf 20192999 20192999)) (.spT (.spC (.spT (.lf 13562385 13562385) (.lf 14741804 15005963)) (.spT (.lf 13549273 13549273) (.lf 14734599 14991553))) (.lf 20173334 20173334))) (.spC (.spT (.lf 25481659 25481659) (.lf 30770320 30770320)) (.spT (.lf 25467344 25467344) (.lf 30761354 30761354))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13536225 13536225) (.lf 14717153 14981617)) (.spT (.lf 13523239 13523239) (.lf 14709960 14967231))) (.lf 20153960 20153960)) (.spT (.spC (.spT (.lf 13510316 13510316) (.lf 14697701 14952953)) (.spT (.lf 13497456 13497456) (.lf 14690532 14945783))) (.lf 20134873 20134873))) (.spC (.spT (.lf 25453348 25453348) (.lf 30752737 30752737)) (.spT (.lf 25439669 25439669) (.lf 30744465 30744465)))) (.spT (.spC (.spT (.spC (.spT (.lf 13484657 13484657) (.lf 14676182 14931658)) (.spT (.lf 13471921 13471921) (.lf 14661864 14917340))) (.lf 19932027 20269387)) (.spT (.spC (.spT (.lf 13459245 13459245) (.lf 14654726 14907678)) (.spT (.lf 13446631 13446631) (.lf 14640421 14893373))) (.lf 19912600 20249927))) (.spC (.spT (.lf 25426304 25426304) (.lf 30736536 30736536)) (.spT (.lf 25413249 25413249) (.lf 30728946 30728946)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13434077 13434077) (.lf 14633307 14885187)) (.spT (.lf 13421584 13421584) (.lf 14619017 14863752))) (.lf 19893206 20236524)) (.spT (.spC (.spT (.lf 13409151 13409151) (.lf 14609322 14859980)) (.spT (.lf 13396778 13396778) (.lf 14595069 14845727))) (.spC (.lf 19880942 20232603) (.lf 19880942 20232603)))) (.spC (.spT (.lf 25400501 25400501) (.lf 30721691 30721691)) (.spT (.lf 25388058 25388058) (.lf 30714770 30714770)))) (.spT (.spC (.spT (.spC (.spT (.lf 13384464 13384464) (.lf 14592451 14837438)) (.spT (.lf 13372209 13372209) (.lf 14578228 14823215))) (.spC (.lf 19861537 20204834) (.lf 19861537 20204834))) (.spT (.spC (.spT (.lf 13360013 13360013) (.lf 14563992 14809025)) (.spT (.lf 13347875 13347875) (.lf 14549783 14794817))) (.spC (.lf 19858942 20185389) (.lf 19858942 20185389)))) (.spC (.spT (.lf 25375917 25375917) (.lf 30708178 30708178)) (.spT (.lf 25364074 25364074) (.lf 30701913 30701913))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13335796 13335796) (.lf 14542679 14783992)) (.spT (.lf 13323774 13323774) (.lf 14528484 14776894))) (.spC (.lf 19839558 20188677) (.lf 19820183 20159615))) (.spT (.spC (.spT (.lf 13311810 13311810) (.lf 14521372 14760138)) (.spT (.lf 13299903 13299903) (.lf 14507191 14753047))) (.spC (.lf 19820164 20169218) (.lf 19810486 20149862)))) (.spC (.spT (.lf 25352528 25352528) (.lf 30695973 30695973)) (.spT (.lf 25341275 25341275) (.lf 30690353 30690353)))) (.spT (.spC (.spT (.spC (.spT (.lf 13288054 13288054) (.lf 14496709 14735787)) (.spT (.lf 13276260 13276260) (.lf 14489631 14728708))) (.spC (.lf 19800626 20135679) (.lf 19790948 20126002))) (.spT (.spC (.spT (.lf 13264524 13264524) (.lf 14477367 14713319)) (.spT (.lf 13252843 13252843) (.lf 14463257 14706263))) (.spC (.lf 19767235 20124693) (.lf 19767235 20124693)))) (.spC (.spT (.lf 25330313 25330313) (.lf 30685052 30685052)) (.spT (.lf 25319638 25319638) (.lf 30680066 30680066)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39351500 39351500) (.lf 49477328 49477328)) (.spT (.lf 39324603 39324603) (.lf 49457622 49457622))) (.spT (.spC (.lf 38834232 39735925) (.lf 38834232 39735925)) (.lf 49429511 49429511))) (.spC (.spT (.spC (.lf 38796335 39698196) (.lf 38796335 39698196)) (.lf 49394677 49394677)) (.spT (.spC (.lf 38777401 39657992) (.lf 38777401 39657992)) (.lf 49362800 49362800)))) (.spC (.spC (.spT (.spC (.lf 38739551 39620298) (.lf 38739551 39620298)) (.lf 49333804 49333804)) (.spT (.spC (.lf 38720644 39580153) (.lf 38720644 39580153)) (.lf 49307618 49307618))) (.spC (.spT (.spC (.lf 38682831 39542486) (.lf 38682831 39542486)) (.lf 49284174 49284174)) (.spT (.spC (.lf 38663943 39502380) (.lf 38663943 39502380)) (.lf 49263405 49263405))))) (.spC (.spC (.spC (.spT (.spC (.lf 38560127 39398687) (.lf 38560127 39398687)) (.lf 49245248 49245248)) (.spT (.spC (.lf 38541298 39379942) (.lf 38541298 39379942)) (.lf 49229642 49229642))) (.spC (.spT (.spC (.lf 38437450 39339935) (.lf 38437450 39339935)) (.lf 49216530 49216530)) (.spT (.spC (.lf 38437450 39318675) (.lf 38437450 39318675)) (.lf 49205854 49205854)))) (.spC (.spC (.spT (.spC (.lf 38418673 39299939) (.lf 38418673 39299939)) (.lf 49197561 49197561)) (.spT (.spC (.lf 38418673 39257441) (.lf 38418673 39257441)) (.lf 49191600 49191600))) (.spC (.spT (.spC (.lf 38399923 39196275) (.lf 38399923 39196275)) (.lf 49187919 49187919)) (.spT (.spC (.lf 38357445 39175036) (.lf 38357445 39175036)) (.lf 49186471 49186471)))))) = true) :=
  ⟨c4_B0c_sub_145, c4_B0c_sub_146, c4_B0c_sub_147, c4_B0c_sub_148⟩
