-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P02_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:43.652898+00:00
-- url     : https://prove2.me/submissions/093f0ab4-a569-4218-9a28-66cd6d2e08d6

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_55_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12620832 12620832) (.lf 13502593 14316402)) (.spT (.lf 12593960 12593960) (.lf 13476220 14290029))) (.lf 19093849 19093849)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12567243 12567243) (.lf 13456489 14261648)) (.spT (.lf 12540679 12540679) (.lf 13430181 14235341))) (.lf 19047435 19047435)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24283026 24283026) (.lf 26040644 27684530)) (.spT (.lf 24242229 24242229) (.lf 26002555 27633744))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12514268 12514268) (.lf 13400511 14205846)) (.spT (.lf 12488008 12488008) (.lf 13380852 14186187))) (.lf 19001615 19001615)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12461897 12461897) (.lf 13351548 14152828)) (.spT (.lf 12435935 12435935) (.lf 13332028 14126802))) (.lf 18956379 18956379)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24202012 24202012) (.lf 25970170 27605148)) (.spT (.lf 24162364 24162364) (.lf 25944783 27554376))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12410119 12410119) (.lf 13305986 14100435)) (.spT (.lf 12384450 12384450) (.lf 13280048 14074497))) (.lf 18911716 18911716)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12358925 12358925) (.lf 13260595 14050796)) (.spT (.lf 12333544 12333544) (.lf 13234720 14024921))) (.lf 18867618 18867618)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24123276 24123276) (.lf 25906852 27527813)) (.spT (.lf 24084738 24084738) (.lf 25868921 27477238))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12308305 12308305) (.lf 13208915 13996267)) (.spT (.lf 12283207 12283207) (.lf 13189566 13976918))) (.lf 18824073 18824073)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12258249 12258249) (.lf 13163784 13943839)) (.spT (.lf 12233430 12233430) (.lf 13138048 13918103))) (.lf 18781073 18781073)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_55_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24046741 24046741) (.lf 25843633 27443295)) (.spT (.lf 24009274 24009274) (.lf 25805850 27405512))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_55 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12620832 12620832) (.lf 13502593 14316402)) (.spT (.lf 12593960 12593960) (.lf 13476220 14290029))) (.lf 19093849 19093849)) (.spT (.spC (.spT (.lf 12567243 12567243) (.lf 13456489 14261648)) (.spT (.lf 12540679 12540679) (.lf 13430181 14235341))) (.lf 19047435 19047435))) (.spC (.spT (.lf 24283026 24283026) (.lf 26040644 27684530)) (.spT (.lf 24242229 24242229) (.lf 26002555 27633744)))) (.spT (.spC (.spT (.spC (.spT (.lf 12514268 12514268) (.lf 13400511 14205846)) (.spT (.lf 12488008 12488008) (.lf 13380852 14186187))) (.lf 19001615 19001615)) (.spT (.spC (.spT (.lf 12461897 12461897) (.lf 13351548 14152828)) (.spT (.lf 12435935 12435935) (.lf 13332028 14126802))) (.lf 18956379 18956379))) (.spC (.spT (.lf 24202012 24202012) (.lf 25970170 27605148)) (.spT (.lf 24162364 24162364) (.lf 25944783 27554376))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12410119 12410119) (.lf 13305986 14100435)) (.spT (.lf 12384450 12384450) (.lf 13280048 14074497))) (.lf 18911716 18911716)) (.spT (.spC (.spT (.lf 12358925 12358925) (.lf 13260595 14050796)) (.spT (.lf 12333544 12333544) (.lf 13234720 14024921))) (.lf 18867618 18867618))) (.spC (.spT (.lf 24123276 24123276) (.lf 25906852 27527813)) (.spT (.lf 24084738 24084738) (.lf 25868921 27477238)))) (.spT (.spC (.spT (.spC (.spT (.lf 12308305 12308305) (.lf 13208915 13996267)) (.spT (.lf 12283207 12283207) (.lf 13189566 13976918))) (.lf 18824073 18824073)) (.spT (.spC (.spT (.lf 12258249 12258249) (.lf 13163784 13943839)) (.spT (.lf 12233430 12233430) (.lf 13138048 13918103))) (.lf 18781073 18781073))) (.spC (.spT (.lf 24046741 24046741) (.lf 25843633 27443295)) (.spT (.lf 24009274 24009274) (.lf 25805850 27405512)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩) (by decide +kernel) c4_B1a_sub_55_p0 c4_B1a_sub_55_p1) c4_B1a_sub_55_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩) (by decide +kernel) c4_B1a_sub_55_p3 c4_B1a_sub_55_p4) c4_B1a_sub_55_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩) (by decide +kernel) c4_B1a_sub_55_p6 c4_B1a_sub_55_p7) c4_B1a_sub_55_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩) (by decide +kernel) c4_B1a_sub_55_p9 c4_B1a_sub_55_p10) c4_B1a_sub_55_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12620832 12620832) (.lf 13502593 14316402)) (.spT (.lf 12593960 12593960) (.lf 13476220 14290029))) (.lf 19093849 19093849)) (.spT (.spC (.spT (.lf 12567243 12567243) (.lf 13456489 14261648)) (.spT (.lf 12540679 12540679) (.lf 13430181 14235341))) (.lf 19047435 19047435))) (.spC (.spT (.lf 24283026 24283026) (.lf 26040644 27684530)) (.spT (.lf 24242229 24242229) (.lf 26002555 27633744)))) (.spT (.spC (.spT (.spC (.spT (.lf 12514268 12514268) (.lf 13400511 14205846)) (.spT (.lf 12488008 12488008) (.lf 13380852 14186187))) (.lf 19001615 19001615)) (.spT (.spC (.spT (.lf 12461897 12461897) (.lf 13351548 14152828)) (.spT (.lf 12435935 12435935) (.lf 13332028 14126802))) (.lf 18956379 18956379))) (.spC (.spT (.lf 24202012 24202012) (.lf 25970170 27605148)) (.spT (.lf 24162364 24162364) (.lf 25944783 27554376))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12410119 12410119) (.lf 13305986 14100435)) (.spT (.lf 12384450 12384450) (.lf 13280048 14074497))) (.lf 18911716 18911716)) (.spT (.spC (.spT (.lf 12358925 12358925) (.lf 13260595 14050796)) (.spT (.lf 12333544 12333544) (.lf 13234720 14024921))) (.lf 18867618 18867618))) (.spC (.spT (.lf 24123276 24123276) (.lf 25906852 27527813)) (.spT (.lf 24084738 24084738) (.lf 25868921 27477238)))) (.spT (.spC (.spT (.spC (.spT (.lf 12308305 12308305) (.lf 13208915 13996267)) (.spT (.lf 12283207 12283207) (.lf 13189566 13976918))) (.lf 18824073 18824073)) (.spT (.spC (.spT (.lf 12258249 12258249) (.lf 13163784 13943839)) (.spT (.lf 12233430 12233430) (.lf 13138048 13918103))) (.lf 18781073 18781073))) (.spC (.spT (.lf 24046741 24046741) (.lf 25843633 27443295)) (.spT (.lf 24009274 24009274) (.lf 25805850 27405512)))))) = true) :=
  c4_B1a_sub_55
